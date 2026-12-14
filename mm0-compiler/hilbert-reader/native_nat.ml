(* Continuation bits occupy the high bits of octets 1, 2, 4, 8, ... .
   All other bits contribute to the unsigned, big-endian magnitude. *)
let read channel =
  let rec step pos boundary previous_bits acc =
    let byte = input_byte channel in
    let at_boundary = pos = boundary in
    let bits = if at_boundary then 7 else 8 in
    if acc > Int64.shift_right_logical Int64.max_int bits then failwith "Nat overflow";
    let payload = if at_boundary then byte land 127 else byte in
    let value = Int64.logor (Int64.shift_left acc bits) (Int64.of_int payload) in
    if not at_boundary then step (pos + 1) boundary previous_bits value
    else if byte < 128 then begin
      if pos > 1 && Int64.shift_right_logical value previous_bits = 0L
      then failwith "nonminimal Nat";
      value
    end else if pos = 16 then failwith "Nat overflow"
    else step (pos + 1) (2 * pos) (if pos = 1 then 7 else previous_bits + 4 * pos - 1) value
  in step 1 1 0 0L
