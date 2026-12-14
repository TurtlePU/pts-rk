-- Run from the build directory, after the last LaTeX pass.
local pdf = assert(pdfe.open(arg[1] or "PTSrk_internal-consistency.pdf"))
local catalog = pdfe.getcatalog(pdf)
local expected, counts, destinations, pages = {}, {}, {}, {}
for line in io.lines("rocq-links.tsv") do
  local key, count = line:match("^(%S+)\t(%d+)$")
  expected[assert(key, line)] = tonumber(count)
end
for number, page in ipairs(pdfe.pagestotable(pdf)) do pages[page[3]] = number end

local function visit_names(node, read)
  for i = 1, node.Kids and #node.Kids or 0 do visit_names(node.Kids[i], read) end
  for i = 1, node.Names and #node.Names or 0, 2 do read(node.Names[i], node.Names[i+1]) end
end

visit_names(catalog.Names.Dests, function(key, target)
  if not key:match("^rocq%.") then return end
  assert(expected[key] and not destinations[key], "Unexpected or duplicate destination: " .. key)
  local dest = target.D
  local _, _, ref = pdfe.getfromarray(dest, 1)
  assert(dest[2] == "XYZ" and type(dest[4]) == "number", key)
  destinations[key] = assert(pages[ref], key)
end)

local total = 0
for _, number in pairs(pages) do
  local links = pdfe.getpage(pdf, number).Annots
  for i = 1, links and #links or 0 do
    local link = links[i]
    if link.A and link.A.S == "GoTo" then
      local key = link.A.D
      if type(key) == "string" and key:match("^rocq%.") then
        assert(expected[key] and destinations[key] and number < destinations[key], key)
        local rect = link.Rect
        assert(rect[3] > rect[1] and rect[4] > rect[2], "Empty badge: " .. key)
        counts[key] = (counts[key] or 0) + 1
        total = total + 1
      end
    end
  end
end
local targets = 0
for key, count in pairs(expected) do
  assert(counts[key] == count, key .. ": expected " .. count .. ", found " .. (counts[key] or 0))
  targets = targets + 1
end

local attached = false
visit_names(catalog.Names.EmbeddedFiles, function(key, spec)
  if key == "Rocq-sources.zip" then
    local file = assert(io.open(key, "rb"))
    assert(pdfe.readwholestream(spec.EF.F, true) == file:read("*a"), "Source attachment mismatch")
    file:close()
    attached = true
  end
end)
assert(attached, "Missing source attachment")
print(string.format("%d PDF badges reach %d Rocq declarations; source attachment verified.", total, targets))
