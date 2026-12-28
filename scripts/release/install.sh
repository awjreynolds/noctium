#!/bin/bash
set -euo pipefail

usage() {
  cat >&2 <<'TEXT'
usage: install.sh [--rehearsal] verify  DOWNLOADS PUBLIC_KEY
       install.sh [--rehearsal] install DOWNLOADS PUBLIC_KEY DESTINATION

DOWNLOADS holds the archive, noctium-VERSION.sha256 and noctium-VERSION.sha256.sig.
PUBLIC_KEY is Noctium's allowed-signers file. Get it from another place than the downloads.
Nothing here uses the network.
TEXT
  exit 2
}

refuse() {
  echo "REFUSED $*" >&2
  exit 1
}

rehearsal=
[[ ${1:-} != --rehearsal ]] || {
  rehearsal=1
  shift
}
case "${1:-}:$#" in
verify:3 | install:4) ;;
*) usage ;;
esac
action=$1
downloads=$(cd "$2" && pwd -P)
key=$(cd "$(dirname "$3")" && pwd -P)/$(basename "$3")
[[ -f $key ]] || refuse "there is no public key file $key"

case "$(uname -sm)" in
"Darwin arm64") platform=macos-arm64 ;;
*) refuse "there is no Noctium release for $(uname -sm)" ;;
esac

lists=("$downloads"/noctium-*.sha256)
[[ ${#lists[@]} == 1 && -f ${lists[0]} ]] || refuse "expected one noctium-VERSION.sha256 in $downloads"
list=${lists[0]}
version=$(basename "$list" .sha256)
version=${version#noctium-}
[[ $version =~ ^[0-9]+\.[0-9]+\.[0-9]+(-rehearsal)?$ ]] || refuse "unexpected version $version"
[[ $version != *-rehearsal || -n $rehearsal ]] || refuse "$version is a rehearsal and no release"
[[ -f $list.sig ]] || refuse "the signature $list.sig is missing"

parent=${TMPDIR:-/tmp}
if [[ $action == install ]]; then
  mkdir -p "$(dirname "$4")"
  parent=$(cd "$(dirname "$4")" && pwd -P)
  destination=$parent/$(basename "$4")
  [[ ! -e $destination && ! -L $destination ]] || refuse "$destination already exists"
fi
stage=$(mktemp -d "$parent/.noctium-check.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
cp "$list" "$stage/list"
cp "$list.sig" "$stage/list.sig"

/usr/bin/ssh-keygen -Y verify -f "$key" -I noctium-release -n noctium-release \
  -s "$stage/list.sig" <"$stage/list" || refuse "the signature is not valid for $key"

name=noctium-$version-$platform
awk -v name="$name.tar.xz" 'NF == 2 && $2 == name' "$stage/list" >"$stage/row"
[[ $(wc -l <"$stage/row") -eq 1 ]] || refuse "the signed list names no $name.tar.xz"
[[ -f $downloads/$name.tar.xz ]] || refuse "$name.tar.xz is not in $downloads"
(cd "$downloads" && /usr/bin/shasum -a 256 -c "$stage/row") ||
  refuse "$name.tar.xz is changed or incomplete"

[[ $(/usr/bin/xattr "$downloads/$name.tar.xz") != *com.apple.quarantine* ]] ||
  refuse "a browser marked the archive, so macOS can stop its programs. The signature and digest" \
    "are good. Run: xattr -d com.apple.quarantine '$downloads/$name.tar.xz'"

mkdir "$stage/unpacked"
/usr/bin/tar -xJf "$downloads/$name.tar.xz" -C "$stage/unpacked"
[[ $(ls -A "$stage/unpacked") == "$name" ]] || refuse "the archive holds more than $name"
root=$stage/unpacked/$name
cd "$root"
for part in CONTENTS.sha256 CONTENTS.links release.json; do
  [[ -f $part && ! -L $part ]] || refuse "the release has no $part"
done
{
  find . -type f ! -path ./CONTENTS.sha256
  find . ! -type f ! -type d ! -type l
} | LC_ALL=C sort >"$stage/found"
cut -c67- CONTENTS.sha256 | LC_ALL=C sort >"$stage/listed"
diff "$stage/listed" "$stage/found" >&2 || refuse "the release has missing or additional files"
find . -type l | LC_ALL=C sort | while IFS= read -r link; do
  printf '%s -> %s\n' "$link" "$(readlink "$link")"
done >"$stage/links"
LC_ALL=C sort CONTENTS.links | diff - "$stage/links" >&2 || refuse "the release has other links"
/usr/bin/shasum -a 256 -c --quiet CONTENTS.sha256 || refuse "a file of the release is changed"

field() {
  /usr/bin/plutil -extract "$1" raw -o - release.json
}
[[ $(field platform) == "$platform" ]] || refuse "the release is for $(field platform)"
[[ $(field version) == "$version" ]] || refuse "the release calls itself $(field version)"
[[ $(field problems) == 0 || -n $rehearsal ]] || refuse "the release lists open problems"
needed=$(field minimumSystem)
system=$(sw_vers -productVersion)
[[ $(printf '%s\n' "$needed" "$system" | sort -V | head -n 1) == "$needed" ]] ||
  refuse "macOS $system is older than $needed"
answer=$(bin/noctium --version) || refuse "bin/noctium does not start"
[[ $answer == "Noctium $(field compilerVersion) (Lean "* ]] || refuse "bin/noctium answers $answer"

cd "$downloads"
if [[ $action == install ]]; then
  mv "$root" "$destination"
  echo "INSTALLED $answer in $destination"
  echo "Add it to your PATH: export PATH=\"$destination/bin:\$PATH\""
else
  echo "VERIFIED $answer, commit $(/usr/bin/plutil -extract commit raw -o - "$root/release.json")"
fi
