local pdf = assert(pdfe.open(arg[1]))
local catalog = pdfe.getcatalog(pdf)
local function visit(node, f)
  for i = 1, node.Kids and #node.Kids or 0 do visit(node.Kids[i], f) end
  for i = 1, node.Names and #node.Names or 0, 2 do f(node.Names[i], node.Names[i + 1]) end
end
local matched = false
visit(catalog.Names.EmbeddedFiles, function(key, spec)
  if key == "Rocq-sources.zip" then
    local source = assert(io.open(key, "rb"))
    assert(pdfe.readwholestream(spec.EF.F, true) == source:read("*a"))
    source:close()
    matched = true
  end
end)
assert(matched, "missing proof sources")
print(string.format("%d pages; embedded Rocq sources match the working tree.", #pdfe.pagestotable(pdf)))

-- Match the theorem badges and the explicit prose link to their PDF destination.
local aux = assert(io.open("PTS-crk.aux", "r"))
local records = aux:read("*a")
aux:close()
local destination = assert(records:match("\\newlabel{checked}{{[^}]*}{[^}]*}{[^}]*}{([^}]+)}"))
local expected = 0
for line in io.lines("PTS-crk.tex") do
  if line:match("^:::") and line:find("\\checked", 1, true) then expected = expected + 1 end
  if line:find("<#checked>", 1, true) then expected = expected + 1 end
end
local known, count = false, 0
visit(catalog.Names.Dests, function(key) if key == destination then known = true end end)
for i = 1, #pdfe.pagestotable(pdf) do
  local annots = pdfe.getpage(pdf, i).Annots
  for j = 1, annots and #annots or 0 do
    local action = annots[j].A
    if action and action.S == "GoTo" and action.D == destination then count = count + 1 end
  end
end
assert(known and count == expected and expected > 0, "source link count: " .. count .. "/" .. expected)
print(string.format("%d source links resolve to the verification section.", count))
