(module
  (memory (export "memory") 1)
  (global $top (mut i32) (i32.const 2048))  ;; next free byte
  (global $base (mut i32) (i32.const 0))    ;; first byte after permanent code
  (global $cursor (mut i32) (i32.const 0))
  (global $end (mut i32) (i32.const 0))     ;; exclusive input end
  (global $written (mut i32) (i32.const 0))
  ;; Each row: field count, binder count, leading lambdas, subject tail, type tail.
  (data (i32.const 512)
    "100AZ "                                           ;; U
    "232xr 320Ce 321Ce 211BZ 210Bo 233xB "              ;; P1–P6
    "330Ce 322CZ 331Ce 332Ca 333CZ "                    ;; P7–P11
    "12201 1201a 1211a 1221A 220Ba 221Ba 222BZ "        ;; I1–I7
    "24413 2403m 2413m 2423m 2433b 2443A "              ;; K1–K6
    "340Cm 341Cm 342Cm 343Cv 344CZ "                    ;; K7–K11
    "320Co 321Co 322CZ 330Ca 331Ca 332Ca 333CZ "        ;; K12–K18
    "366fg 360gs 361gs 362gs 363gs 364gw 365gj 366gC "  ;; S1–S8
    "430Dh 431Dh 432Dh 433DZ "                          ;; S9–S12
    "440Ds 441Ds 442Ds 443Ds 444DZ "                    ;; S13–S17
    "450Ds 451Ds 452Ds 453Ds 454Dk 455DZ "              ;; S18–S23
    "460Ds 461Ds 462Ds 463Ds 464Dk 465Da 466DZ ")       ;; S24–S30
  (data (i32.const 928) "AF1" "A0" "AB11" "AFGHQ4")    ;; P, I, K, S domains
  ;; Postfix definitions. @ applies, > forms Π, + computes ρ, = names a result.
  (data (i32.const 1024)
    "0B>=F" "110@C>>=G" "220@21@0@>>=H" "330@>=Q"
    "10@=x" "20@x@=f" "30@x@=g"
    "AZ+=a" "aZ+=e" "BZ+=v" "Av+=m" "CZ+=c" "avc++=s"
    "AB+=r" "ZZ+=o" "BA+=b" "aBC++=w" "AC+=j" "avZ++=h" "av+=k\00")

  (func $take (param $n i32) (result i32)
    (local $start i32) (local $stop i32) (local $pages i32)
    (local.set $start (global.get $top))
    (local.set $stop (i32.add (local.get $start) (local.get $n)))
    (if (i32.lt_u (local.get $stop) (local.get $start)) (then unreachable))
    (local.set $pages (i32.add (i32.shr_u (i32.sub (local.get $stop) (i32.const 1))
                                         (i32.const 16)) (i32.const 1)))
    (if (i32.gt_u (local.get $pages) (memory.size)) (then
      (if (i32.eq (memory.grow (i32.sub (local.get $pages) (memory.size))) (i32.const -1))
        (then unreachable))))
    (global.set $top (local.get $stop))
    local.get $start)
  (func $pair (param $x i32) (param $y i32) (result i32)
    (local $p i32) (local.set $p (call $take (i32.const 8)))
    (i32.store (local.get $p) (local.get $x))
    (i32.store offset=4 (local.get $p) (local.get $y))
    local.get $p)
  (func $node (param $tag i32) (param $a i32) (param $b i32) (param $env i32) (result i32)
    (call $pair (local.get $tag) (local.get $a))
    (drop (call $pair (local.get $b) (local.get $env))))

  (func $symbol (param $ch i32) (result i32)
    (local $p i32)
    (if (local.tee $p (i32.load (i32.shl (local.get $ch) (i32.const 2))))
      (then (return (local.get $p))))
    local.get $ch)
  (func $init (local $p i32) (local $ch i32) (local $op i32) (local $s i32) (local $left i32)
    (local.set $p (i32.const 1024))
    (block $done (loop $read
      (local.set $ch (i32.load8_u (local.get $p)))
      (br_if $done (i32.eqz (local.get $ch)))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (if (i32.eq (local.get $ch) (i32.const 61)) (then  ;; =name
        (i32.store (i32.shl (i32.load8_u (local.get $p)) (i32.const 2)) (i32.load (local.get $s)))
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (local.set $s (i32.load offset=4 (local.get $s))) (br $read)))
      (local.set $op (i32.const 0))
      (if (i32.eq (local.get $ch) (i32.const 64)) (then (local.set $op (i32.const 2)))) ;; @
      (if (i32.eq (local.get $ch) (i32.const 62)) (then (local.set $op (i32.const 4)))) ;; >
      (if (i32.eq (local.get $ch) (i32.const 43)) (then (local.set $op (i32.const 5)))) ;; +
      (if (local.get $op) (then
        (local.set $left (i32.load offset=4 (local.get $s)))
        (local.set $s (call $pair
          (call $node (local.get $op) (i32.load (local.get $left)) (i32.load (local.get $s)) (i32.const 0))
          (i32.load offset=4 (local.get $left)))))
        (else (local.set $s (call $pair (call $symbol (local.get $ch)) (local.get $s)))))
      (br $read)))
    (global.set $base (global.get $top))
    (global.set $end (global.get $base)))
  (start $init)

  ;; Compare digit strings by length, then lexicographically. Zero means equal.
  (func $cmp (param $a i32) (param $n i32) (param $b i32) (param $m i32) (result i32)
    (local $diff i32)
    (if (i32.ne (local.get $n) (local.get $m)) (then
      (return (select (i32.const 1) (i32.const -1) (i32.gt_u (local.get $n) (local.get $m))))))
    (loop $digit
      (if (i32.eqz (local.get $n)) (then (return (i32.const 0))))
      (local.set $diff (i32.sub (i32.load8_u (local.get $a)) (i32.load8_u (local.get $b))))
      (if (local.get $diff) (then (return (local.get $diff))))
      (local.set $a (i32.add (local.get $a) (i32.const 1)))
      (local.set $b (i32.add (local.get $b) (i32.const 1)))
      (local.set $n (i32.sub (local.get $n) (i32.const 1))) (br $digit))
    unreachable)
  (func $sort (param $p i32) (param $n i32) (result i32)
    (call $node (i32.const 0) (local.get $p) (local.get $n) (i32.const 0)))
  (func $rho (param $a i32) (param $b i32) (result i32)
    (local $n i32) (local $i i32) (local $src i32) (local $dst i32)
    (local.set $src (i32.load offset=4 (local.get $a)))
    (local.set $i (local.tee $n (i32.load offset=8 (local.get $a))))
    (block $carry (loop $scan
      (br_if $carry (i32.eqz (local.get $i)))
      (local.set $i (i32.sub (local.get $i) (i32.const 1)))
      (br_if $scan (i32.eq (i32.load8_u (i32.add (local.get $src) (local.get $i))) (i32.const 255)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))))
    (if (i32.eqz (local.get $i)) (then (local.set $n (i32.add (local.get $n) (i32.const 1)))))
    (local.set $dst (call $take (local.get $n)))
    (memory.fill (local.get $dst) (i32.const 1) (local.get $n))
    (if (local.get $i) (then
      (memory.copy (local.get $dst) (local.get $src) (local.get $i))
      (local.set $i (i32.sub (i32.add (local.get $dst) (local.get $i)) (i32.const 1)))
      (i32.store8 (local.get $i) (i32.add (i32.load8_u (local.get $i)) (i32.const 1)))))
    (if (i32.lt_s (call $cmp (local.get $dst) (local.get $n)
          (i32.load offset=4 (local.get $b)) (i32.load offset=8 (local.get $b))) (i32.const 0))
      (then (return (local.get $b))))
    (call $sort (local.get $dst) (local.get $n)))

  ;; A frame holds (rank table, newest argument, parent). A closure saves a frame.
  (func $open (param $f i32) (param $x i32) (result i32)
    (local $e i32) (local.set $e (i32.load offset=12 (local.get $f)))
    (call $eval (i32.load offset=8 (local.get $f))
      (call $node (i32.load (local.get $e)) (local.get $x) (local.get $e) (i32.const 0))))
  (func $apply (param $f i32) (param $x i32) (result i32)
    (if (i32.eq (i32.load (local.get $f)) (i32.const 3)) (then
      (return (call $open (local.get $f) (local.get $x)))))
    (call $node (i32.const 2) (local.get $f) (local.get $x) (i32.const 0)))
  (func $eval (param $code i32) (param $e i32) (result i32)
    (local $k i32) (local $a i32) (local $b i32)
    (if (i32.lt_u (local.get $code) (i32.const 128)) (then
      (if (i32.le_u (local.get $code) (i32.const 52)) (then  ;; slots '0'…'4'
        (loop $outer
          (if (i32.eq (local.get $code) (i32.const 48)) (then (return (i32.load offset=4 (local.get $e)))))
          (local.set $e (i32.load offset=8 (local.get $e)))
          (local.set $code (i32.sub (local.get $code) (i32.const 1))) (br $outer))))
      (local.set $k (select (i32.const 0) (i32.sub (local.get $code) (i32.const 64))
                            (i32.eq (local.get $code) (i32.const 90)))) ;; Z, A…D
      (return (i32.load (i32.add (i32.load (local.get $e)) (i32.shl (local.get $k) (i32.const 2)))))))
    (local.set $k (i32.load (local.get $code)))
    (local.set $a (call $eval (i32.load offset=4 (local.get $code)) (local.get $e)))
    (local.set $b (i32.load offset=8 (local.get $code)))
    (if (i32.eq (local.get $k) (i32.const 2)) (then
      (return (call $apply (local.get $a) (call $eval (local.get $b) (local.get $e))))))
    (if (i32.eq (local.get $k) (i32.const 5)) (then
      (return (call $rho (local.get $a) (call $eval (local.get $b) (local.get $e))))))
    (call $node (local.get $k) (local.get $a) (local.get $b) (local.get $e)))

  ;; Read back an annotated normal tree. A neutral application stays an application.
  (func $quote (param $v i32) (param $d i32) (result i32)
    (local $k i32) (local $a i32) (local $b i32)
    (local.set $k (i32.load (local.get $v)))
    (if (i32.eqz (local.get $k)) (then (return (local.get $v))))
    (local.set $a (i32.load offset=4 (local.get $v)))
    (if (i32.eq (local.get $k) (i32.const 1)) (then
      (return (call $pair (i32.const 1) (i32.sub (i32.sub (local.get $d) (i32.const 1)) (local.get $a))))))
    (local.set $a (call $quote (local.get $a) (local.get $d)))
    (if (i32.eq (local.get $k) (i32.const 2))
      (then (local.set $b (i32.load offset=8 (local.get $v))))
      (else (local.set $b (call $open (local.get $v) (call $pair (i32.const 1) (local.get $d))))
            (local.set $d (i32.add (local.get $d) (i32.const 1)))))
    (call $node (local.get $k) (local.get $a) (call $quote (local.get $b) (local.get $d)) (i32.const 0)))
  (func $emit (param $v i32)
    (local $k i32) (local $a i32) (local $n i32)
    (i32.store8 (call $take (i32.const 1)) (local.tee $k (i32.load (local.get $v))))
    (local.set $a (i32.load offset=4 (local.get $v)))
    (if (i32.eqz (local.get $k)) (then
      (local.set $n (i32.load offset=8 (local.get $v)))
      (memory.copy (call $take (local.get $n)) (local.get $a) (local.get $n))
      (i32.store8 (call $take (i32.const 1)) (i32.const 0)) (return)))
    (if (i32.eq (local.get $k) (i32.const 1)) (then
      (i32.store (call $take (i32.const 4)) (local.get $a)) (return)))
    (call $emit (local.get $a)) (call $emit (i32.load offset=8 (local.get $v))))
  (func $equal (param $a i32) (param $b i32) (result i32)
    (local $mark i32) (local $p i32) (local $q i32)
    (if (i32.eq (local.get $a) (local.get $b)) (then (return (i32.const 1))))
    (local.set $mark (global.get $top))
    (local.set $a (call $quote (local.get $a) (i32.const 0)))
    (local.set $b (call $quote (local.get $b) (i32.const 0)))
    (local.set $p (global.get $top)) (call $emit (local.get $a))
    (local.set $q (global.get $top)) (call $emit (local.get $b))
    (i32.eqz (call $cmp (local.get $p) (i32.sub (local.get $q) (local.get $p))
                        (local.get $q) (i32.sub (global.get $top) (local.get $q))))
    (global.set $top (local.get $mark)))

  (func $telescope (param $tag i32) (result i32)
    (if (i32.lt_u (local.get $tag) (i32.const 13)) (then (return (i32.const 928))))
    (if (i32.lt_u (local.get $tag) (i32.const 20)) (then (return (i32.const 931))))
    (if (i32.lt_u (local.get $tag) (i32.const 38)) (then (return (i32.const 933))))
    i32.const 937)
  (func $wrap (param $tel i32) (param $n i32) (param $lams i32) (param $tail i32) (result i32)
    (local $body i32) (local.set $body (call $symbol (local.get $tail)))
    (loop $binder
      (if (i32.eqz (local.get $n)) (then (return (local.get $body))))
      (local.set $n (i32.sub (local.get $n) (i32.const 1)))
      (local.set $body (call $node
        (select (i32.const 3) (i32.const 4) (i32.lt_u (local.get $n) (local.get $lams)))
        (call $symbol (i32.load8_u (i32.add (local.get $tel) (local.get $n))))
        (local.get $body) (i32.const 0)))
      (br $binder)) unreachable)
  (func $digit (param $p i32) (result i32)
    (i32.sub (i32.load8_u (local.get $p)) (i32.const 48)))
  (func $leaf (param $tag i32) (result i32)
    (local $row i32) (local $fields i32) (local $i i32) (local $start i32)
    (local $tel i32) (local $lams i32) (local $e i32)
    (local.set $row (i32.add (i32.const 512) (i32.mul (i32.sub (local.get $tag) (i32.const 1)) (i32.const 6))))
    (local.set $fields (call $take (i32.const 20)))
    (i32.store (local.get $fields) (call $sort (i32.const 0) (i32.const 0)))
    (loop $field
      (local.set $start (global.get $cursor))
      (block $zero (loop $scan
        (if (i32.eq (global.get $cursor) (global.get $end)) (then (return (i32.const 0))))
        (br_if $zero (i32.eqz (i32.load8_u (global.get $cursor))))
        (global.set $cursor (i32.add (global.get $cursor) (i32.const 1))) (br $scan)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (i32.store (i32.add (local.get $fields) (i32.shl (local.get $i) (i32.const 2)))
        (call $sort (local.get $start) (i32.sub (global.get $cursor) (local.get $start))))
      (global.set $cursor (i32.add (global.get $cursor) (i32.const 1)))
      (br_if $field (i32.lt_u (local.get $i) (call $digit (local.get $row)))))
    (local.set $tel (call $telescope (local.get $tag)))
    (local.set $lams (call $digit (i32.add (local.get $row) (i32.const 2))))
    (local.set $e (call $node (local.get $fields) (i32.const 0) (i32.const 0) (i32.const 0)))
    (call $pair
      (call $eval (call $wrap (local.get $tel) (call $digit (i32.add (local.get $row) (i32.const 1)))
                              (local.get $lams) (i32.load8_u offset=3 (local.get $row))) (local.get $e))
      (call $eval (call $wrap (local.get $tel) (local.get $lams) (i32.const 0)
                              (i32.load8_u offset=4 (local.get $row))) (local.get $e))))

  (func $checked (param $f i32) (param $x i32) (result i32)
    (local $ty i32) (local.set $ty (i32.load offset=4 (local.get $f)))
    (if (i32.ne (i32.load (local.get $ty)) (i32.const 4)) (then (return (i32.const 0))))
    (if (i32.eqz (call $equal (i32.load offset=4 (local.get $ty)) (i32.load offset=4 (local.get $x))))
      (then (return (i32.const 0))))
    (call $pair (call $apply (i32.load (local.get $f)) (i32.load (local.get $x)))
                (call $open (local.get $ty) (i32.load (local.get $x)))))
  (func (export "prepare") (param $n i32) (result i32)
    (global.set $top (global.get $base))
    (global.set $written (i32.const 0))
    (call $take (local.get $n))
    (global.set $end (global.get $top)))
  (func (export "size") (result i32) (global.get $written))
  (func (export "run") (result i32)
    (local $s i32) (local $tag i32) (local $x i32) (local $term i32) (local $ty i32) (local $out i32)
    (global.set $top (global.get $end))
    (global.set $cursor (global.get $base))
    (global.set $written (i32.const 0))
    (block $done (loop $read
      (br_if $done (i32.eq (global.get $cursor) (global.get $end)))
      (local.set $tag (i32.load8_u (global.get $cursor)))
      (global.set $cursor (i32.add (global.get $cursor) (i32.const 1)))
      (if (local.get $tag) (then
        (if (i32.gt_u (local.get $tag) (i32.const 67)) (then (return (i32.const 0))))
        (local.set $term (call $leaf (local.get $tag))))
        (else
          (if (i32.eqz (local.get $s)) (then (return (i32.const 0))))
          (local.set $x (i32.load (local.get $s))) (local.set $s (i32.load offset=4 (local.get $s)))
          (if (i32.eqz (local.get $s)) (then (return (i32.const 0))))
          (local.set $term (call $checked (i32.load (local.get $s)) (local.get $x)))
          (local.set $s (i32.load offset=4 (local.get $s)))))
      (if (i32.eqz (local.get $term)) (then (return (i32.const 0))))
      (local.set $s (call $pair (local.get $term) (local.get $s))) (br $read)))
    (if (i32.eqz (local.get $s)) (then (return (i32.const 0))))
    (if (i32.load offset=4 (local.get $s)) (then (return (i32.const 0))))
    (local.set $term (i32.load (local.get $s)))
    (local.set $ty (call $quote (i32.load offset=4 (local.get $term)) (i32.const 0)))
    (local.set $term (call $quote (i32.load (local.get $term)) (i32.const 0)))
    (local.set $out (global.get $top))
    (call $emit (local.get $term)) (call $emit (local.get $ty))
    (global.set $written (i32.sub (global.get $top) (local.get $out)))
    local.get $out))
