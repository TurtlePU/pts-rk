-- Check the URI and the artwork underneath each Rocq annotation.
local function read(path)
  local f = assert(io.open(path))
  local text = f:read("*a")
  f:close()
  return text
end

-- Read the page operators emitted by XeLaTeX. A string or comment containing
-- operator-like text must not affect the graphics-state stack.
local lpeg = require("lpeg")
local P, S, V, C, Ct = lpeg.P, lpeg.S, lpeg.V, lpeg.C, lpeg.Ct
local whitespace = S(" \t\r\n\f\0")
local delimiter = S("()<>[]{}/%")
local string_literal = P{P("(") * (P("\\") * P(1) + V(1) + (1 - S("()\\")))^0 * P(")")}
local skip = whitespace + P("%") * (1 - S("\r\n"))^0 + string_literal
           + P("<") * -P("<") * (1 - P(">"))^0 * P(">")
local word = (1 - whitespace - delimiter)^1
local tokens = Ct((skip + C(P("<<") + P(">>") + P("/") * word + word + delimiter))^0) * -P(1)
local function contents(s)
  if pdfe.type(s) == "pdfe.stream" then return (pdfe.readwholestream(s, true)) end
  local parts = {}
  for i = 1, #s do parts[i] = pdfe.readwholestream(s[i], true) end
  return table.concat(parts, "\n")
end

-- graphicx imports the source PDF page as a Form XObject. Identify it by
-- its paint instructions and its decoded image and alpha mask. Resource
-- names may change on import and have meaning only in their own dictionary.
local function image_paint(s, resources)
  local ops = assert(tokens:match(contents(s)))
  local image
  for i, op in ipairs(ops) do
    if op == "Do" then
      local name = ops[i-1]:match("^/(.+)$")
      local obj = name and resources and resources.XObject and resources.XObject[name]
      if image or not obj or obj.Subtype ~= "Image" then return end
      image, ops[i-1] = obj, "/image"
    end
  end
  if image then return table.concat(ops, " "), image end
end
local badge = assert(pdfe.open("tex/rocq-badge.pdf"))
local reference = pdfe.getpage(badge, 1)
local paint, pixels = image_paint(reference.Contents, reference.Resources)
assert(paint and pixels and pixels.SMask, "Expected a badge PDF with a masked image")
local function image_bytes(x)
  return pdfe.readwholestream(x, true)
end
local rgb, alpha = image_bytes(pixels), image_bytes(pixels.SMask)
local function same_art(form)
  if form.Subtype ~= "Form" then return false end
  local ops, x = image_paint(form, form.Resources)
  return ops == paint and x.Width == pixels.Width and x.Height == pixels.Height
     and x.BitsPerComponent == pixels.BitsPerComponent and x.ColorSpace == pixels.ColorSpace
     and x.SMask and image_bytes(x) == rgb and image_bytes(x.SMask) == alpha
end

-- PDF concatenates a local transform on the right of the current transform.
local identity = {1, 0, 0, 1, 0, 0}
local function compose(m, t)
  return {m[1]*t[1]+m[3]*t[2], m[2]*t[1]+m[4]*t[2],
          m[1]*t[3]+m[3]*t[4], m[2]*t[3]+m[4]*t[4],
          m[1]*t[5]+m[3]*t[6]+m[5], m[2]*t[5]+m[4]*t[6]+m[6]}
end
local function bounds(m, box)
  local x, y = {}, {}
  for _, a in ipairs({box[1], box[3]}) do
    for _, b in ipairs({box[2], box[4]}) do
      x[#x+1], y[#y+1] = m[1]*a+m[3]*b+m[5], m[2]*a+m[4]*b+m[6]
    end
  end
  return {math.min(table.unpack(x)), math.min(table.unpack(y)),
          math.max(table.unpack(x)), math.max(table.unpack(y))}
end
local function page_badges(page)
  local drawings, forms = {}, {}
  local objects = page.Resources.XObject
  if not objects then return drawings end
  for name in pairs(pdfe.dictionarytotable(objects)) do
    local form = objects[name]
    if same_art(form) then forms["/" .. name] = form end
  end
  local ops, matrix, stack = assert(tokens:match(contents(page.Contents))), identity, {}
  for i, op in ipairs(ops) do
    if op == "q" then stack[#stack+1] = matrix
    elseif op == "Q" then matrix = assert(table.remove(stack), "Unbalanced PDF graphics state")
    elseif op == "cm" then
      local t = {}
      for j = 1, 6 do t[j] = assert(tonumber(ops[i-7+j]), "Invalid PDF matrix") end
      matrix = compose(matrix, t)
    elseif op == "Do" and forms[ops[i-1]] then
      local form = forms[ops[i-1]]
      drawings[#drawings+1] = bounds(compose(matrix, form.Matrix or identity), form.BBox)
    end
  end
  return drawings
end
local function coincides(art, link)
  -- XeTeX uses the artwork bounds. LuaTeX includes hyperref's one-point
  -- margin and the line box, which extends a little farther vertically.
  local padding = {art[1]-link[1], art[2]-link[2], link[3]-art[3], link[4]-art[4]}
  for i, gap in ipairs(padding) do
    local limit = i % 2 == 1 and 1.1 or 3
    if gap < -0.02 or gap > limit then return false end
  end
  return true
end

local expected, seen = {}, {}
for name in read(arg[2] or "Explicit_PTSrk.tex"):gmatch("[\\%%]RocqLink{([%w_]+%.[%w_]+)}") do
  expected[name] = (expected[name] or 0) + 1
end
local listing = read("rocq.html")
local doc = assert(pdfe.open(arg[1] or "Explicit_PTSrk.pdf"))
for p = 1, #pdfe.pagestotable(doc) do
  local page = pdfe.getpage(doc, p)
  local drawings = page_badges(page)
  local ann = page.Annots
  for i = 1, ann and #ann or 0 do
    local link = ann[i]
    local action = link.A
    local name = action and action.URI and action.URI:match("^rocq%.html#(.+)$")
    if name then
      assert(expected[name] and listing:find('id="' .. name .. '"', 1, true), name)
      local found
      for j, box in ipairs(drawings) do
        if coincides(box, link.Rect) then found = j; break end
      end
      assert(found, ("Missing or misplaced Rocq artwork for %s on page %d"):format(name, p))
      table.remove(drawings, found)
      seen[name] = (seen[name] or 0) + 1
    end
  end
  assert(#drawings == 0, "Rocq artwork without a matching link on page " .. p)
end
local count = 0
for name, n in pairs(expected) do
  assert(seen[name] == n, "Missing PDF link to " .. name)
  count = count + n
end
assert(count > 0)
print(("Checked %d linked Rocq badges against the artwork and declaration anchors."):format(count))
