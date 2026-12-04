(module
  (memory (export "memory") 1)
  (global $top (mut i32) (i32.const 512))
  (global $cursor (mut i32) (i32.const 512))
  (global $end (mut i32) (i32.const 512))
  (global $written (mut i32) (i32.const 0))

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

  (func $pair (param $a i32) (param $b i32) (result i32)
    (local $p i32) (local.set $p (call $take (i32.const 8)))
    (i32.store (local.get $p) (local.get $a))
    (i32.store offset=4 (local.get $p) (local.get $b))
    local.get $p)
  (func $node (param $tag i32) (param $a i32) (param $b i32) (result i32)
    (local $p i32) (local.set $p (call $take (i32.const 12)))
    (i32.store (local.get $p) (local.get $tag))
    (i32.store offset=4 (local.get $p) (local.get $a))
    (i32.store offset=8 (local.get $p) (local.get $b))
    local.get $p)
  (func $sort (param $digits i32) (param $length i32) (result i32)
    (if (i32.eqz (local.get $length)) (then (return (i32.const 16))))
    (call $node (i32.const 0) (local.get $digits) (local.get $length)))

  (func $get (param $xs i32) (param $i i32) (result i32)
    (i32.load offset=4 (i32.add (local.get $xs) (i32.shl (local.get $i) (i32.const 2)))))
  (func $last (param $xs i32) (result i32)
    (call $get (local.get $xs) (i32.sub (i32.load (local.get $xs)) (i32.const 1))))
  (func $push (param $xs i32) (param $x i32) (result i32)
    (local $n i32) (local $bytes i32) (local $p i32)
    (local.set $n (i32.load (local.get $xs)))
    (local.set $bytes (i32.shl (local.get $n) (i32.const 2)))
    (local.set $p (call $take (i32.const 4)))
    (i32.store (local.get $p) (i32.add (local.get $n) (i32.const 1)))
    (memory.copy (call $take (local.get $bytes)) (i32.add (local.get $xs) (i32.const 4)) (local.get $bytes))
    (i32.store (call $take (i32.const 4)) (local.get $x))
    local.get $p)

  (data (i32.const 32)
    "\00\0c\04"             ;; P (Π-type combinator): Ua, Family, A
    "\00\04"                 ;; I: Ua, A
    "\00\01\04\05"           ;; K: Ua, Ub, A, B
    "\00\0c\0d\0e\0f\04"     ;; S: Ua, Family, Motive, Branch, Section, A
    "\04\08")                ;; subsidiary products: A, Bx

  (data (i32.const 64)
    "\02\03\02\08" "\03\02\00\03" "\03\02\01\03" "\02\01\01\03"   ;; P1–4
    "\02\01\00\03" "\02\03\03\08" "\03\03\00\03" "\03\02\02\03"   ;; P5–8
    "\03\03\01\03" "\03\03\02\03" "\03\03\03\03"                  ;; P9–11
    "\01\02\02\06" "\01\02\00\04" "\01\02\01\04" "\01\02\02\04"   ;; I1–4
    "\02\02\00\03" "\02\02\01\03" "\02\02\02\03"                  ;; I5–7
    "\02\04\04\07" "\02\04\00\04" "\02\04\01\04" "\02\04\02\04"   ;; K1–4
    "\02\04\03\04" "\02\04\04\04" "\03\04\00\03" "\03\04\01\03"   ;; K5–8
    "\03\04\02\03" "\03\04\03\03" "\03\04\04\03" "\03\02\00\03"   ;; K9–12
    "\03\02\01\03" "\03\02\02\03" "\03\03\00\03" "\03\03\01\03"   ;; K13–16
    "\03\03\02\03" "\03\03\03\03"                                 ;; K17–18
    "\03\06\06\0a" "\03\06\00\0b" "\03\06\01\0b" "\03\06\02\0b"   ;; S1–4
    "\03\06\03\0b" "\03\06\04\0b" "\03\06\05\0b" "\03\06\06\0b"   ;; S5–8
    "\04\03\00\03" "\04\03\01\03" "\04\03\02\03" "\04\03\03\03"   ;; S9–12
    "\04\04\00\03" "\04\04\01\03" "\04\04\02\03" "\04\04\03\03"   ;; S13–16
    "\04\04\04\03" "\04\05\00\03" "\04\05\01\03" "\04\05\02\03"   ;; S17–20
    "\04\05\03\03" "\04\05\04\03" "\04\05\05\03" "\04\06\00\03"   ;; S21–24
    "\04\06\01\03" "\04\06\02\03" "\04\06\03\03" "\04\06\04\03"   ;; S25–28
    "\04\06\05\03" "\04\06\06\03")                                ;; S29–30

  (func $telescope (param $tag i32) (result i32)
    (if (i32.lt_u (local.get $tag) (i32.const 13)) (then (return (i32.const 32))))
    (if (i32.lt_u (local.get $tag) (i32.const 20)) (then (return (i32.const 35))))
    (if (i32.lt_u (local.get $tag) (i32.const 38)) (then (return (i32.const 37))))
    i32.const 41)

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

  (func $succ (param $a i32) (result i32)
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
    (call $sort (local.get $dst) (local.get $n)))

  (func $max (param $a i32) (param $b i32) (result i32)
    (select (local.get $a) (local.get $b)
      (i32.ge_s (call $cmp (i32.load offset=4 (local.get $a)) (i32.load offset=8 (local.get $a))
                           (i32.load offset=4 (local.get $b)) (i32.load offset=8 (local.get $b))) (i32.const 0))))
  (func $rho (param $a i32) (param $b i32) (result i32)
    (call $max (call $succ (local.get $a)) (local.get $b)))

  (func $spine (param $p i32) (param $end i32) (param $split i32)
               (param $tail i32) (param $r i32) (param $xs i32) (result i32)
    (local $s i32)
    (if (i32.eq (local.get $p) (local.get $end)) (then
      (return (call $part (local.get $tail) (local.get $r) (local.get $xs)))))
    (local.set $s (call $take (i32.const 28)))
    (i32.store (local.get $s) (select (i32.const 3) (i32.const 4) (i32.lt_u (local.get $p) (local.get $split))))
    (i32.store offset=4  (local.get $s) (local.get $p))
    (i32.store offset=8  (local.get $s) (local.get $end))
    (i32.store offset=12 (local.get $s) (local.get $split))
    (i32.store offset=16 (local.get $s) (local.get $tail))
    (i32.store offset=20 (local.get $s) (local.get $r))
    (i32.store offset=24 (local.get $s) (local.get $xs))
    local.get $s)

  (func $domain (param $s i32) (result i32)
    (call $part (i32.load8_u (i32.load offset=4 (local.get $s)))
                (i32.load offset=20 (local.get $s)) (i32.load offset=24 (local.get $s))))
  (func $advance (param $s i32) (param $x i32) (result i32)
    (call $spine (i32.add (i32.load offset=4 (local.get $s)) (i32.const 1))
      (i32.load offset=8 (local.get $s)) (i32.load offset=12 (local.get $s))
      (i32.load offset=16 (local.get $s)) (i32.load offset=20 (local.get $s))
      (call $push (i32.load offset=24 (local.get $s)) (local.get $x))))
  (func $apply (param $f i32) (param $x i32) (result i32)
    (local $k i32) (local.set $k (i32.load (local.get $f)))
    (if (i32.eq (local.get $k) (i32.const 3)) (then (return (call $advance (local.get $f) (local.get $x)))))
    (if (i32.or (i32.eqz (local.get $k)) (i32.eq (local.get $k) (i32.const 4))) (then unreachable))
    (call $node (i32.const 2) (local.get $f) (local.get $x)))

  (func $pi (param $length i32) (param $tail i32) (param $r i32) (param $xs i32) (result i32)
    (call $spine (i32.const 47) (i32.add (i32.const 47) (local.get $length))
                 (i32.const 47) (local.get $tail) (local.get $r) (local.get $xs)))

  (func $part (param $p i32) (param $r i32) (param $xs i32) (result i32)
    (local $x i32) (local $head i32)
    (if (i32.lt_u (local.get $p) (i32.const 3)) (then (return (call $get (local.get $r) (local.get $p)))))
    (if (i32.eq (local.get $p) (i32.const 3)) (then (return (call $last (local.get $r))))) ;; LastUniverse
    (if (i32.le_u (local.get $p) (i32.const 5)) (then ;; A, B
      (return (call $get (local.get $xs) (i32.sub (local.get $p) (i32.const 4))))))
    (if (i32.eq (local.get $p) (i32.const 6)) (then (return (call $last (local.get $xs))))) ;; ITerm
    (if (i32.eq (local.get $p) (i32.const 7)) (then (return (call $get (local.get $xs) (i32.const 2))))) ;; KTerm
    (if (i32.eq (local.get $p) (i32.const 8)) (then ;; Bx
      (return (call $apply (call $get (local.get $xs) (i32.const 1)) (call $last (local.get $xs))))))
    (if (i32.eq (local.get $p) (i32.const 9)) (then ;; Cxy
      (return (call $apply (call $apply (call $get (local.get $xs) (i32.const 2))
                                        (call $get (local.get $xs) (i32.const 3)))
                           (call $get (local.get $xs) (i32.const 4))))))

    (if (i32.le_u (local.get $p) (i32.const 11)) (then ;; STerm, SType
      (local.set $x (call $last (local.get $xs)))
      (local.set $head (call $get (local.get $xs)
        (select (i32.const 3) (i32.const 2) (i32.eq (local.get $p) (i32.const 10)))))
      (return (call $apply (call $apply (local.get $head) (local.get $x))
                           (call $apply (call $get (local.get $xs) (i32.const 4)) (local.get $x))))))
    (if (i32.eq (local.get $p) (i32.const 12)) (then ;; Family
      (return (call $pi (i32.const 1) (i32.const 1) (local.get $r) (local.get $xs)))))
    (if (i32.eq (local.get $p) (i32.const 13)) (then ;; Motive
      (return (call $pi (i32.const 2) (i32.const 2) (local.get $r) (local.get $xs)))))
    (if (i32.eq (local.get $p) (i32.const 14)) (then ;; Branch
      (return (call $pi (i32.const 2) (i32.const 9) (local.get $r) (local.get $xs)))))
    (call $pi (i32.const 1) (i32.const 8) (local.get $r) (local.get $xs))) ;; Section

  (func $rank (param $p i32) (param $r i32) (result i32)
    (local $a i32) (local $b i32)
    (if (i32.le_u (local.get $p) (i32.const 3)) (then (return (i32.const 16)))) ;; universe
    (local.set $a (call $get (local.get $r) (i32.const 0)))
    (if (i32.eq (local.get $p) (i32.const 4)) (then (return (local.get $a)))) ;; A
    (if (i32.eq (local.get $p) (i32.const 12)) (then (return (call $succ (local.get $a))))) ;; Family
    (local.set $b (call $get (local.get $r) (i32.const 1)))
    (if (i32.or (i32.eq (local.get $p) (i32.const 5)) (i32.eq (local.get $p) (i32.const 8)))
      (then (return (local.get $b)))) ;; B, Bx
    (if (i32.eq (local.get $p) (i32.const 11)) (then (return (call $get (local.get $r) (i32.const 2))))) ;; SType
    (if (i32.eq (local.get $p) (i32.const 13)) (then (return (call $succ (call $max (local.get $a) (local.get $b)))))) ;; Motive
    (if (i32.eq (local.get $p) (i32.const 14)) (then ;; Branch
      (return (call $rho (local.get $a) (call $rho (local.get $b) (call $get (local.get $r) (i32.const 2)))))))
    (if (i32.eq (local.get $p) (i32.const 15)) (then (return (call $rho (local.get $a) (local.get $b))))) ;; Section
    unreachable)

  (func $instantiate (param $row i32) (param $tel i32) (param $r i32) (result i32)
    (local $end i32) (local $split i32) (local $tail i32) (local $typeTail i32)
    (local $tr i32) (local $i i32) (local $rank i32)
    (local.set $end (i32.add (local.get $tel) (i32.load8_u offset=1 (local.get $row))))
    (local.set $split (i32.add (local.get $tel) (i32.load8_u offset=2 (local.get $row))))
    (local.set $tail (i32.load8_u offset=3 (local.get $row)))
    (local.set $tr (local.get $r))
    (if (i32.or (i32.eq (local.get $tail) (i32.const 6)) (i32.eq (local.get $tail) (i32.const 7)))
      (then (local.set $typeTail (i32.const 4))) ;; I, K : A
      (else (if (i32.eq (local.get $tail) (i32.const 10))
        (then (local.set $typeTail (i32.const 11))) ;; S : SType
        (else
          (local.set $rank (call $rank (local.get $tail) (local.get $r)))
          (local.set $i (local.get $end))
          (block $done (loop $fold
            (br_if $done (i32.eq (local.get $i) (local.get $split)))
            (local.set $i (i32.sub (local.get $i) (i32.const 1)))
            (local.set $rank (call $rho (call $rank (i32.load8_u (local.get $i)) (local.get $r)) (local.get $rank)))
            (br $fold)))
          (local.set $typeTail (i32.const 3)) (local.set $tr (call $push (local.get $r) (local.get $rank)))))))
    (call $judgement
      (call $spine (local.get $tel) (local.get $end) (local.get $split) (local.get $tail) (local.get $r) (i32.const 0))
      (call $spine (local.get $tel) (local.get $split) (local.get $tel) (local.get $typeTail) (local.get $tr) (i32.const 0))))

  (func $quote (param $v i32) (param $d i32) (result i32)
    (local $k i32) (local $a i32) (local $b i32)
    (local.set $k (i32.load (local.get $v)))
    (if (i32.eqz (local.get $k)) (then (return (local.get $v)))) ;; Sort
    (if (i32.eq (local.get $k) (i32.const 1)) (then ;; level to index
      (return (call $pair (i32.const 1)
        (i32.sub (i32.sub (local.get $d) (i32.const 1)) (i32.load offset=4 (local.get $v)))))))
    (if (i32.eq (local.get $k) (i32.const 2)) (then ;; neutral application
      (return (call $node (i32.const 2) (call $quote (i32.load offset=4 (local.get $v)) (local.get $d))
                                        (call $quote (i32.load offset=8 (local.get $v)) (local.get $d))))))
    (local.set $a (call $quote (call $domain (local.get $v)) (local.get $d)))
    (local.set $b (call $advance (local.get $v) (call $pair (i32.const 1) (local.get $d))))
    (call $node (local.get $k) (local.get $a) (call $quote (local.get $b) (i32.add (local.get $d) (i32.const 1)))))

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

  (func $equal (param $a i32) (param $b i32) (param $depth i32) (result i32)
    (local $mark i32) (local $p i32) (local $q i32)
    (if (i32.eq (local.get $a) (local.get $b)) (then (return (i32.const 1))))
    (local.set $mark (global.get $top))
    (local.set $a (call $quote (local.get $a) (local.get $depth)))
    (local.set $b (call $quote (local.get $b) (local.get $depth)))
    (local.set $p (global.get $top)) (call $emit (local.get $a))
    (local.set $q (global.get $top)) (call $emit (local.get $b))
    (i32.eqz (call $cmp (local.get $p) (i32.sub (local.get $q) (local.get $p))
                        (local.get $q) (i32.sub (global.get $top) (local.get $q))))
    (global.set $top (local.get $mark)))

  (func $inferTy (param $t i32) (param $ctx i32) (result i32)
    (local $k i32) (local $f i32) (local $x i32) (local $dom i32) (local $a i32) (local $b i32)
    (local.set $k (i32.load (local.get $t)))
    (if (i32.eqz (local.get $k)) (then (return (i32.const 16)))) ;; 𝒰_r : 𝒰_0
    (if (i32.eq (local.get $k) (i32.const 1)) (then
      (local.set $x (i32.load offset=4 (local.get $t)))
      (if (i32.ge_u (local.get $x) (i32.load (local.get $ctx))) (then (return (i32.const 0))))
      (return (call $get (local.get $ctx) (local.get $x)))))
    (if (i32.eq (local.get $k) (i32.const 2)) (then
      (local.set $f (call $inferTy (i32.load offset=4 (local.get $t)) (local.get $ctx)))
      (if (i32.ne (i32.load (local.get $f)) (i32.const 4)) (then (return (i32.const 0))))
      (local.set $x (i32.load offset=8 (local.get $t)))
      (if (i32.eqz (call $checkTy (local.get $x) (call $domain (local.get $f)) (local.get $ctx)))
        (then (return (i32.const 0))))
      (return (call $advance (local.get $f) (local.get $x)))))

    (if (i32.eq (local.get $k) (i32.const 3)) (then (return (i32.const 0)))) ;; lambda
    (local.set $dom (call $domain (local.get $t)))
    (local.set $a (call $inferTy (local.get $dom) (local.get $ctx)))
    (if (i32.or (i32.eqz (local.get $a)) (i32.load (local.get $a))) (then (return (i32.const 0))))
    (local.set $x (call $pair (i32.const 1) (i32.load (local.get $ctx))))
    (local.set $b (call $inferTy (call $advance (local.get $t) (local.get $x))
                                 (call $push (local.get $ctx) (local.get $dom))))
    (if (i32.or (i32.eqz (local.get $b)) (i32.load (local.get $b))) (then (return (i32.const 0))))
    (call $rho (local.get $a) (local.get $b)))

  (func $checkTy (param $t i32) (param $expected i32) (param $ctx i32) (result i32)
    (local $d i32) (local $dom i32) (local $x i32) (local $ty i32)
    (local.set $d (i32.load (local.get $ctx)))
    (if (i32.eq (i32.load (local.get $t)) (i32.const 3)) (then
      (if (i32.ne (i32.load (local.get $expected)) (i32.const 4)) (then (return (i32.const 0))))
      (local.set $dom (call $domain (local.get $t)))
      (if (i32.eqz (call $equal (local.get $dom) (call $domain (local.get $expected)) (local.get $d)))
        (then (return (i32.const 0))))
      (local.set $x (call $pair (i32.const 1) (local.get $d)))
      (return (call $checkTy (call $advance (local.get $t) (local.get $x))
        (call $advance (local.get $expected) (local.get $x)) (call $push (local.get $ctx) (local.get $dom))))))
    (local.set $ty (call $inferTy (local.get $t) (local.get $ctx)))
    (if (i32.eqz (local.get $ty)) (then (return (i32.const 0))))
    (call $equal (local.get $ty) (local.get $expected) (local.get $d)))

  (func $judgement (param $t i32) (param $ty i32) (result i32)
    (local $mark i32) (local $u i32) (local $ok i32)
    (local.set $mark (global.get $top))
    (local.set $u (call $inferTy (local.get $ty) (i32.const 0)))
    (if (local.get $u) (then
      (if (i32.eqz (i32.load (local.get $u))) (then
        (local.set $ok (call $checkTy (local.get $t) (local.get $ty) (i32.const 0)))))))
    (global.set $top (local.get $mark))
    (if (local.get $ok) (then (return (call $pair (local.get $t) (local.get $ty)))))
    i32.const 0)
  (func $checked (param $f i32) (param $arg i32) (result i32)
    (local $ty i32) (local $x i32) (local.set $ty (i32.load offset=4 (local.get $f)))
    (if (i32.ne (i32.load (local.get $ty)) (i32.const 4)) (then (return (i32.const 0))))
    (if (i32.eqz (call $equal (call $domain (local.get $ty)) (i32.load offset=4 (local.get $arg)) (i32.const 0)))
      (then (return (i32.const 0))))
    (local.set $x (i32.load (local.get $arg)))
    (call $judgement (call $apply (i32.load (local.get $f)) (local.get $x))
                     (call $advance (local.get $ty) (local.get $x))))

  (func $readRank (result i32)
    (local $start i32) (local $p i32)
    (local.set $start (global.get $cursor)) (local.set $p (local.get $start))
    (block $zero (loop $scan
      (if (i32.eq (local.get $p) (global.get $end)) (then (return (i32.const 0))))
      (br_if $zero (i32.eqz (i32.load8_u (local.get $p))))
      (local.set $p (i32.add (local.get $p) (i32.const 1))) (br $scan)))
    (global.set $cursor (i32.add (local.get $p) (i32.const 1)))
    (call $sort (local.get $start) (i32.sub (local.get $p) (local.get $start))))

  (func $leaf (param $tag i32) (result i32)
    (local $row i32) (local $r i32) (local $u i32)
    (if (i32.eq (local.get $tag) (i32.const 1)) (then
      (local.set $u (call $readRank))
      (if (i32.eqz (local.get $u)) (then (return (i32.const 0))))
      (return (call $judgement (local.get $u) (i32.const 16)))))
    (local.set $row (i32.add (i32.const 64) (i32.shl (i32.sub (local.get $tag) (i32.const 2)) (i32.const 2))))
    (loop $fields
      (local.set $u (call $readRank))
      (if (i32.eqz (local.get $u)) (then (return (i32.const 0))))
      (local.set $r (call $push (local.get $r) (local.get $u)))
      (br_if $fields (i32.lt_u (i32.load (local.get $r)) (i32.load8_u (local.get $row)))))
    (call $instantiate (local.get $row) (call $telescope (local.get $tag)) (local.get $r)))

  (func (export "prepare") (param $n i32) (result i32)
    (global.set $top (i32.const 512))
    (global.set $written (i32.const 0))
    (call $take (local.get $n))
    (global.set $end (global.get $top)))
  (func (export "size") (result i32) (global.get $written))

  (func (export "run") (result i32)
    (local $s i32) (local $tag i32) (local $x i32) (local $term i32) (local $ty i32) (local $out i32)
    (global.set $top (global.get $end))
    (global.set $cursor (i32.const 512))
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
