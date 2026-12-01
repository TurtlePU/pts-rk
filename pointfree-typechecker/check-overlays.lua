-- Verify the PDF layer controls against the panels declared in the manuscript.
local manuscript = assert(io.open(arg[2], "r"))
local expected = 0
for line in manuscript:lines() do
    if line == "%collapsedOverlay" or line:match("^%%collapsedOverlay%[[%w_+%-]+%]$") then
        expected = expected + 1
    end
end
manuscript:close()

local doc = assert(pdfe.open(arg[1]))
local layers = assert(pdfe.getcatalog(doc).OCProperties)
local function ref(array, index)
    local _, _, id = pdfe.getfromarray(array, index)
    return assert(id, "Expected a PDF object reference")
end
local function members(array)
    local result = {}
    for i = 1, #array do result[ref(array, i)] = true end
    return result
end
local hidden, radio = members(layers.D.OFF), members(layers.D.RBGroups[1])
local starts, nextFrame, closes = {}, {}, {}
for page in ipairs(pdfe.pagestotable(doc)) do
    local links = pdfe.getpage(doc, page).Annots
    for i = 1, links and #links or 0 do
        local link = links[i]
        if link.A and link.A.S == "SetOCGState" then
            local state = link.A.State
            local target = ref(state, 2)
            if not link.OC then
                assert(state[1] == "ON" and not starts[target], "Invalid panel control")
                starts[target] = page
            else
                local source = ref(link.OC.VE, 2)
                if state[1] == "OFF" then
                    assert(target == source, "Close targets another frame")
                    closes[source] = page
                else
                    assert(state[1] == "ON", "Invalid navigation control")
                    nextFrame[source] = nextFrame[source] or {}
                    nextFrame[source][target] = page
                end
            end
        end
    end
end
local count, reached = 0, {}
local function visit(frame, page)
    if reached[frame] then return end
    assert(hidden[frame] and radio[frame] and closes[frame] == page, "Invalid overlay frame")
    reached[frame] = true
    for target, at in pairs(nextFrame[frame] or {}) do
        assert(at == page and (nextFrame[target] or {})[frame] == page, "Broken frame navigation")
        visit(target, page)
    end
end
for frame, page in pairs(starts) do count = count + 1; visit(frame, page) end
assert(count == expected and count > 0, "Mismatch between manuscript panels and PDF controls")
for i = 1, #layers.OCGs do assert(reached[ref(layers.OCGs, i)], "Unreachable PDF layer") end
print(string.format("%d collapsed panels, %d reachable and closable frames", count, #layers.OCGs))
