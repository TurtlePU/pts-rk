(module
  (memory (export "memory") 17 17)
  (global $end (mut i32) (i32.const 0))
  (global $pos (mut i32) (i32.const 0))
  (global $start (mut i32) (i32.const 0))
  (global $length (mut i32) (i32.const 0))
  (func $peek (result i32)
    (if (result i32) (i32.lt_u (global.get $pos) (global.get $end))
      (then (i32.load8_u (global.get $pos)))
      (else (i32.const -1))))
  (func $advance
    (global.set $pos (i32.add (global.get $pos) (i32.const 1))))
  (func $skip (param $comments i32) (local $c i32)
    (loop $again
      (local.set $c (call $peek))
      (if (i32.or (i32.eq (local.get $c) (i32.const 32))
                  (i32.eq (local.get $c) (i32.const 10)))
        (then (call $advance) (br $again)))
      (if (i32.and (local.get $comments) (i32.eq (local.get $c) (i32.const 45)))
        (then
          (if (i32.ge_u (i32.add (global.get $pos) (i32.const 1)) (global.get $end)) (then (return)))
          (if (i32.ne (i32.load8_u offset=1 (global.get $pos)) (i32.const 45)) (then (return)))
          (global.set $pos (i32.add (global.get $pos) (i32.const 2)))
          (loop $comment
            (local.set $c (call $peek))
            (if (i32.le_s (local.get $c) (i32.const 0)) (then (return)))
            (call $advance)
            (br_if $comment (i32.ne (local.get $c) (i32.const 10))))
          (br $again)))))
  (func $take (param $byte i32) (param $comments i32) (result i32)
    (call $skip (local.get $comments))
    (if (i32.ne (call $peek) (local.get $byte)) (then (return (i32.const 0))))
    (call $advance)
    (i32.const 1))
  (func $initial (param $c i32) (result i32)
    (i32.or (i32.eq (local.get $c) (i32.const 95))
      (i32.lt_u (i32.sub (i32.or (local.get $c) (i32.const 32)) (i32.const 97)) (i32.const 26))))
  (func $id (param $comments i32) (result i32) (local $c i32)
    (call $skip (local.get $comments))
    (global.set $start (global.get $pos))
    (if (i32.eqz (call $initial (call $peek))) (then (return (i32.const 0))))
    (loop $letters
      (call $advance)
      (local.set $c (call $peek))
      (br_if $letters (i32.or (call $initial (local.get $c))
        (i32.lt_u (i32.sub (local.get $c) (i32.const 48)) (i32.const 10)))))
    (global.set $length (i32.sub (global.get $pos) (global.get $start)))
    (i32.eqz (i32.and (i32.eq (global.get $length) (i32.const 1))
      (i32.eq (i32.load8_u (global.get $start)) (i32.const 95)))))
  ;; Compare the most recent identifier with a variable-length byte span.
  (func $matches (param $p i32) (param $size i32) (result i32) (local $i i32)
    (if (i32.ne (global.get $length) (local.get $size)) (then (return (i32.const 0))))
    (loop $bytes
      (if (i32.ne (i32.load8_u (i32.add (global.get $start) (local.get $i)))
                  (i32.load8_u (i32.add (local.get $p) (local.get $i))))
        (then (return (i32.const 0))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br_if $bytes (i32.lt_u (local.get $i) (local.get $size))))
    (i32.const 1))
  (func $math (param $needsContent i32) (result i32) (local $first i32)
    (call $advance)
    (call $skip (i32.const 0))
    (local.set $first (global.get $pos))
    (loop $content
      (if (i32.le_s (call $peek) (i32.const 0)) (then (return (i32.const 0))))
      (if (i32.ne (call $peek) (i32.const 36)) (then (call $advance) (br $content))))
    (if (i32.and (local.get $needsContent) (i32.eq (global.get $pos) (local.get $first)))
      (then (return (i32.const 0))))
    (call $advance)
    (i32.const 1))
  (func $body (param $kind i32) (param $concrete i32) (result i32)
    (local $c i32) (local $closing i32) (local $result i32) (local $mathSeen i32)
    (loop $next
      (call $skip (i32.const 1))
      (local.set $c (call $peek))
      (if (i32.le_s (local.get $c) (i32.const 0)) (then (return (i32.const 0))))
      ;; For a transparent definition consume its complete "= $ body $ ;" suffix.
      (if (i32.and (i32.eq (local.get $kind) (i32.const 3)) (i32.eq (local.get $c) (i32.const 61))) (then
        (if (i32.or (local.get $closing) (i32.eqz (local.get $result))) (then (return (i32.const 0))))
        (call $advance) (call $skip (i32.const 1))
        (if (i32.ne (call $peek) (i32.const 36)) (then (return (i32.const 0))))
        (if (i32.eqz (call $math (i32.const 1))) (then (return (i32.const 0))))
        (return (call $take (i32.const 59) (i32.const 1)))))
      (if (i32.eq (local.get $c) (i32.const 36)) (then
        (if (i32.eq (local.get $kind) (i32.const 3)) (then (return (i32.const 0))))
        (if (i32.eqz (call $math (i32.const 1))) (then (return (i32.const 0))))
        (local.set $mathSeen (i32.or (local.get $mathSeen) (local.get $result)))
        (br $next)))
      (call $advance)
      (if (i32.eq (local.get $c) (i32.const 59)) (then
        (return (i32.and (i32.eqz (local.get $closing)) (i32.and (local.get $result)
          (i32.or (i32.eq (local.get $kind) (i32.const 2))
            (select (local.get $concrete) (local.get $mathSeen) (i32.eq (local.get $kind) (i32.const 3)))))))))
      (if (i32.or (i32.eq (local.get $c) (i32.const 40)) (i32.eq (local.get $c) (i32.const 123))) (then
        (if (i32.or (local.get $closing) (local.get $result)) (then (return (i32.const 0))))
        (local.set $closing (select (i32.const 41) (i32.const 125) (i32.eq (local.get $c) (i32.const 40))))
        (br $next)))
      (if (i32.or (i32.eq (local.get $c) (i32.const 41)) (i32.eq (local.get $c) (i32.const 125))) (then
        (if (i32.ne (local.get $closing) (local.get $c)) (then (return (i32.const 0))))
        (local.set $closing (i32.const 0)) (br $next)))
      (if (i32.eq (local.get $c) (i32.const 58)) (then
        (if (i32.eqz (local.get $closing)) (then
          (if (local.get $result) (then (return (i32.const 0))))
          (local.set $result (i32.const 1))))
        (br $next)))
      (br_if $next (call $initial (local.get $c)))
      (br_if $next (i32.lt_u (i32.sub (local.get $c) (i32.const 48)) (i32.const 10)))
      (br_if $next (i32.eq (local.get $c) (i32.const 46)))
      (br_if $next (i32.eq (local.get $c) (i32.const 61)))
      (br_if $next (i32.eq (local.get $c) (i32.const 62))))
    (i32.const 0))
  (func $notation (result i32) (local $c i32)
    (loop $more
      (call $skip (i32.const 1))
      (local.set $c (call $peek))
      (if (i32.le_s (local.get $c) (i32.const 0)) (then (return (i32.const 0))))
      (if (i32.eq (local.get $c) (i32.const 36))
        (then (if (i32.eqz (call $math (i32.const 0))) (then (return (i32.const 0)))))
        (else
          (call $advance)
          (if (i32.eq (local.get $c) (i32.const 59)) (then (return (i32.const 1))))))
      (br $more))
    (i32.const 0))
  (data (i32.const 1048576) "sorttermdefaxiomtheoremstrictpureprovablefreedelimiterprefixinfixlinfixrcoercionnotation")
  (func $kind (result i32)
    (if (i32.eqz (call $id (i32.const 1))) (then (return (i32.const 0))))
    (if (call $matches (i32.const 1048576) (i32.const 4)) (then (return (i32.const 1)))) ;; sort
    (if (call $matches (i32.const 1048580) (i32.const 4)) (then (return (i32.const 2)))) ;; term
    (if (call $matches (i32.const 1048584) (i32.const 3)) (then (return (i32.const 3)))) ;; def
    (if (call $matches (i32.const 1048587) (i32.const 5)) (then (return (i32.const 4)))) ;; axiom
    (if (call $matches (i32.const 1048592) (i32.const 7)) (then (return (i32.const 5)))) ;; theorem
    (if (call $matches (i32.const 1048599) (i32.const 6)) (then (return (i32.const 6)))) ;; strict
    (if (call $matches (i32.const 1048605) (i32.const 4)) (then (return (i32.const 6)))) ;; pure
    (if (call $matches (i32.const 1048609) (i32.const 8)) (then (return (i32.const 6)))) ;; provable
    (if (call $matches (i32.const 1048617) (i32.const 4)) (then (return (i32.const 6)))) ;; free
    (if (call $matches (i32.const 1048621) (i32.const 9)) (then (return (i32.const 7)))) ;; delimiter
    (if (call $matches (i32.const 1048630) (i32.const 6)) (then (return (i32.const 7)))) ;; prefix
    (if (call $matches (i32.const 1048636) (i32.const 6)) (then (return (i32.const 7)))) ;; infixl
    (if (call $matches (i32.const 1048642) (i32.const 6)) (then (return (i32.const 7)))) ;; infixr
    (if (call $matches (i32.const 1048648) (i32.const 8)) (then (return (i32.const 7)))) ;; coercion
    (if (call $matches (i32.const 1048656) (i32.const 8)) (then (return (i32.const 7)))) ;; notation
    (i32.const 0))
  (func $read (param $n i32) (param $nameLen i32) (param $concrete i32) (result i32)
    (local $kind i32) (local $modified i32) (local $found i32) (local $index i32) (local $match i32)
    (if (i32.or (i32.eqz (local.get $nameLen)) (i32.gt_u (local.get $nameLen) (i32.const 1048576)))
      (then (return (i32.const -1))))
    (if (i32.gt_u (local.get $n) (i32.sub (i32.const 1048576) (local.get $nameLen)))
      (then (return (i32.const -1))))
    (global.set $pos (i32.const 0)) (global.set $end (local.get $n))
    (local.set $found (i32.const -1))
    (loop $decl
      (call $skip (i32.const 1))
      (if (i32.eq (call $peek) (i32.const -1)) (then (return (local.get $found))))
      (local.set $modified (i32.const 0))
      (loop $flags
        (local.set $kind (call $kind))
        (if (i32.eq (local.get $kind) (i32.const 6)) (then
          (local.set $modified (i32.const 1)) (br $flags))))
      (if (i32.eqz (local.get $kind)) (then (return (i32.const -1))))
      (if (i32.and (local.get $modified) (i32.ne (local.get $kind) (i32.const 1))) (then (return (i32.const -1))))
      (if (i32.eq (local.get $kind) (i32.const 7)) (then
        (if (i32.eqz (call $notation)) (then (return (i32.const -1))))
        (br $decl)))
      (if (i32.eqz (call $id (i32.const 1))) (then (return (i32.const -1))))
      (local.set $match (call $matches (local.get $n) (local.get $nameLen)))
      (if (i32.eq (local.get $kind) (i32.const 1)) (then
        (if (i32.eqz (call $take (i32.const 59) (i32.const 1))) (then (return (i32.const -1)))))
       (else
        (if (i32.eqz (call $body (local.get $kind) (local.get $concrete))) (then (return (i32.const -1))))
        (if (i32.ge_u (local.get $kind) (i32.const 4)) (then
          (if (local.get $match) (then
            (if (i32.or (i32.ne (local.get $kind) (i32.const 5)) (i32.ge_s (local.get $found) (i32.const 0)))
              (then (return (i32.const -1))))
            (local.set $found (local.get $index))))
          (local.set $index (i32.add (local.get $index) (i32.const 1)))))))
      (br $decl))
    (i32.const -1))
  (func (export "read") (param $n i32) (param $nameLen i32) (result i32)
    (call $read (local.get $n) (local.get $nameLen) (i32.const 0)))
  (func (export "readConcrete") (param $n i32) (param $nameLen i32) (result i32)
    (call $read (local.get $n) (local.get $nameLen) (i32.const 1))))
