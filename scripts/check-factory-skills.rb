# Run from the repository root. Check the source, host link, and version together.
require "yaml"

sources = Dir.glob(".agents/skills/*/SKILL.md")
names = sources.map { |path| File.basename(File.dirname(path)) }.sort
abort "No repository skills found" if names.empty?

links = Dir.children(".claude/skills").sort
abort "Claude skill inventory differs from .agents/skills" unless links == names

versions = File.read("docs/agents/versions.md").scan(
  /^\| \[([\w-]+)\]\(\.\.\/\.\.\/\.agents\/skills\/\1\/SKILL\.md\) \| `\d+\.\d+\.\d+` \|$/
).flatten.sort
abort "Factory skill version table differs from .agents/skills" unless versions == names

sources.each do |path|
  name = File.basename(File.dirname(path))
  link = ".claude/skills/#{name}"
  abort "Invalid Claude skill link: #{link}" unless File.symlink?(link) &&
    File.readlink(link) == "../../.agents/skills/#{name}"
  header = File.read(path)[/\A---\n(.*?)\n---\n/m, 1]
  abort "Missing skill frontmatter: #{path}" unless header
  data = YAML.safe_load(header)
  abort "Invalid skill metadata: #{path}" unless data.is_a?(Hash) && data["name"] == name &&
    data["description"].is_a?(String) && !data["description"].strip.empty?
end
puts "Verified #{names.size} repository skills"
