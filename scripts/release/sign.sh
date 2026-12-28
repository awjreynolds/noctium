#!/bin/bash
set -euo pipefail

rehearsal=
[[ ${1:-} != --rehearsal ]] || {
  rehearsal=1
  shift
}
[[ $# -eq 2 && -d $1 && -f $2 && -f ${2%.pub}.pub ]] || {
  echo "usage: sign.sh [--rehearsal] FOLDER_WITH_ARCHIVES SSH_KEY (with SSH_KEY.pub beside it)" >&2
  exit 2
}
here=$(cd "$(dirname "$0")" && pwd -P)
key=$(cd "$(dirname "$2")" && pwd -P)/$(basename "$2")
cd "$1"
archives=(noctium-*.tar.xz)
[[ -f ${archives[0]} ]] || {
  echo "There is no archive in $1" >&2
  exit 1
}
version=
for archive in "${archives[@]}"; do
  [[ $archive =~ ^noctium-([0-9]+\.[0-9]+\.[0-9]+(-rehearsal)?)-[a-z]+-[a-z0-9_]+\.tar\.xz$ ]] ||
    {
      echo "Unexpected archive name $archive" >&2
      exit 1
    }
  [[ -z $version || $version == "${BASH_REMATCH[1]}" ]] ||
    {
      echo "The archives have different versions" >&2
      exit 1
    }
  version=${BASH_REMATCH[1]}
done
[[ $version != *-rehearsal || -n $rehearsal ]] || {
  echo "Refusing to sign a rehearsal" >&2
  exit 1
}
list=noctium-$version.sha256
[[ ! -e $list && ! -e $list.sig ]] || {
  echo "$list already exists" >&2
  exit 1
}
public=noctium-release.pub
if [[ -n $rehearsal ]]; then
  [[ $version == *-rehearsal && ${key##*/} == *TEST* ]] || {
    echo "Rehearsal signing requires a rehearsal archive and a TEST key" >&2
    exit 1
  }
  public=noctium-TEST-release.pub
else
  expected=$(/usr/bin/plutil -extract signerFingerprint raw -o - "$here/owner.json")
  actual=$(/usr/bin/ssh-keygen -lf "${key%.pub}.pub" | awk '{print $2}')
  [[ -n $expected && $actual == "$expected" ]] || {
    echo "Signing key does not match the owner fingerprint" >&2
    exit 1
  }
fi
cp "$here/install.sh" install.sh
/usr/bin/shasum -a 256 install.sh "${archives[@]}" >"$list"
ssh-keygen -Y sign -f "$key" -n noctium-release "$list"
printf 'noctium-release namespaces="noctium-release" %s\n' "$(cut -d' ' -f1,2 "${key%.pub}.pub")" >"$public"
/usr/bin/ssh-keygen -Y verify -f "$public" -I noctium-release -n noctium-release \
  -s "$list.sig" <"$list"
cat "$list"
