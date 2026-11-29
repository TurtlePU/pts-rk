-- Check the introductory hierarchy in the PDF bookmarks.
local headings = {
  "Introduction",
  "Combinatory logic and its purpose",
  "Typed lambda calculi and illative combinatory logic",
  "What the typechecker must know",
}

for _, path in ipairs(arg) do
  local doc = assert(pdfe.open(path))
  local intro = pdfe.getcatalog(doc).Outlines.First
  local item = intro
  for index, title in ipairs(headings) do
    local raw = item.Title:gsub("\\([0-7][0-7][0-7])", function(value)
      return string.char(tonumber(value, 8))
    end)
    local expected = string.char(254, 255) .. title:gsub(".", "\0%0")
    assert(raw == expected, title)
    local destination = index == 1 and "section.1" or "subsection.1." .. (index - 1)
    assert(item.A.D == destination, destination)
    if index > 1 then assert(tostring(item.Parent) == tostring(intro), title) end
    item = index == 1 and intro.First or item.Next
  end
  print(path, "verified Introduction and subsections 1.1, 1.2 and 1.3")
end
