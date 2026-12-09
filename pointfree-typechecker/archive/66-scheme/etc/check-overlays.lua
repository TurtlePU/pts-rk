-- Check the named destinations at the actual positions of the source and appendix links.
local manuscript = assert(io.open(arg[2], "r"))
local listings = 0
for line in manuscript:lines() do
    if line:match("^%%compiled%[[%w_+%-]+%]%s*$") then listings = listings + 1 end
end
manuscript:close()
assert(listings > 0, "No comparisons in the manuscript")

local doc = assert(pdfe.open(arg[1]))
local pages, page_tree = {}, pdfe.pagestotable(doc)
for i, page in ipairs(page_tree) do pages[page[3]] = i end
local last = #page_tree
local body, appendix = pdfe.getpage(doc, 1).MediaBox, pdfe.getpage(doc, last).MediaBox
assert(body[3] - body[1] == appendix[3] - appendix[1], "The appendix must keep the article width")
assert(not pdfe.getcatalog(doc).OCProperties, "Unexpected PDF layers")

local function comparison(name)
    return type(name) == "string" and
        (name:match("^listing%-%d+$") or name:match("^compiled%-%d+%-%d+$"))
end

local destinations, links = {}, {}
local function read_names(node)
    if node.Kids then
        for i = 1, #node.Kids do read_names(node.Kids[i]) end
    end
    for i = 1, node.Names and #node.Names or 0, 2 do
        local name = node.Names[i]
        if comparison(name) then
            local dest = node.Names[i + 1].D
            local _, _, ref = pdfe.getfromarray(dest, 1)
            assert(dest[2] == "XYZ" and type(dest[3]) == "number" and type(dest[4]) == "number", name)
            assert(not dest[5] or dest[5] == 0, name .. " must preserve the reading zoom")
            destinations[name] = {page = assert(pages[ref], name .. " is outside the page tree"), y = dest[4]}
        end
    end
end
read_names(pdfe.getcatalog(doc).Names.Dests)
for _, index in pairs(pages) do
    local annotations = pdfe.getpage(doc, index).Annots
    for i = 1, annotations and #annotations or 0 do
        local link = annotations[i]
        if link.A and link.A.S == "GoTo" and comparison(link.A.D) then
            local name, rect = link.A.D, link.Rect
            assert(destinations[name], "Unknown destination " .. name)
            links[name] = links[name] or {}
            table.insert(links[name], {page = index, y = (rect[2] + rect[4]) / 2})
        end
    end
end

-- Match each control to the heading or declaration at its actual position.
local function follow(from, to)
    local source = assert(destinations[from], from)
    for _, link in ipairs(links[to] or {}) do
        if not link.used and link.page == source.page and math.abs(link.y - source.y) < 24 then
            link.used = true
            return
        end
    end
    error("Missing or misplaced link from " .. from .. " to " .. to)
end

local verified, previous_y = {}, appendix[4]
for i = 1, listings do
    local source, panel = "listing-" .. i, "compiled-" .. i .. "-1"
    local listing, at = assert(destinations[source], source), assert(destinations[panel], panel)
    assert(listing.page < last and at.page == last, "Expected link from article to appendix: " .. panel)
    assert(at.y > appendix[2] and at.y < previous_y, "Comparison out of order or off the page: " .. panel)
    follow(source, panel)
    follow(panel, source)
    previous_y = at.y
    verified[source], verified[panel] = true, true
end
for name in pairs(destinations) do assert(verified[name], "Unreachable destination " .. name) end
for name, controls in pairs(links) do
    for _, link in ipairs(controls) do assert(link.used, "Unexpected link to " .. name) end
end
print(string.format("%d comparisons linked in both directions on the scrolling appendix page", listings))
