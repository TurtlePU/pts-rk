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
local hidden, radio = members(layers.D.OFF), {}
for i = 1, #layers.D.RBGroups do
    for id in pairs(members(layers.D.RBGroups[i])) do radio[id] = i end
end
local starts, entry, owner, nextFrame, closes = {}, {}, {}, {}, {}
for page in ipairs(pdfe.pagestotable(doc)) do
    local links = pdfe.getpage(doc, page).Annots
    for i = 1, links and #links or 0 do
        local link = links[i]
        if link.A and link.A.S == "SetOCGState" then
            local state = link.A.State
            local target = ref(state, 2)
            if not link.OC then
                assert(state[1] == "Toggle" and not starts[target], "Magnifier must toggle its panel")
                assert(#state == 2 or (#state == 4 and state[3] == "ON"), "Invalid opening action")
                starts[target] = page
                entry[target] = #state == 4 and ref(state, 4) or target
            else
                local visible = link.OC.VE
                assert(visible[1] == "And" and (#visible == 2 or #visible == 3), "Invalid link visibility")
                local source, panel = ref(visible, 2), ref(visible, #visible)
                assert(not owner[source] or owner[source] == panel, "Frame has two panels")
                owner[source] = panel
                if state[1] == "OFF" then
                    assert(target == panel, "Close must hide the whole panel")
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
local count, frames, reached, panelGroup = 0, 0, {}, nil
local function visit(frame, panel, page)
    assert(owner[frame] == panel and closes[frame] == page, "Frame belongs to the wrong panel or page")
    if reached[frame] then return end
    if frame ~= panel then
        assert(radio[frame] and radio[frame] == radio[entry[panel]] and radio[frame] ~= radio[panel],
               "Frames must share their own radio group")
        assert((hidden[frame] == true) == (frame ~= entry[panel]), "Invalid initial frame")
    end
    frames = frames + 1
    reached[frame] = true
    for target, at in pairs(nextFrame[frame] or {}) do
        assert(at == page and (nextFrame[target] or {})[frame] == page, "Broken frame navigation")
        visit(target, panel, page)
    end
end
for panel, page in pairs(starts) do
    panelGroup = panelGroup or radio[panel]
    assert(hidden[panel] and radio[panel] and radio[panel] == panelGroup, "Invalid initial panel")
    visit(entry[panel], panel, page)
    reached[panel] = true
    count = count + 1
end
assert(count == expected and count > 0, "Mismatch between manuscript panels and PDF controls")
for i = 1, #layers.OCGs do assert(reached[ref(layers.OCGs, i)], "Unreachable PDF layer") end
print(string.format("%d magnifiers toggle their panels, %d reachable and closable frames", count, frames))
