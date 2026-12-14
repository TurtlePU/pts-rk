(** A logic-free expression for each fixed matrix. The bounded product binds
    slot zero in its body only; the range is evaluated in the outer valuation. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics HFiniteMarginSemantics HSetSemantics.
From CutTransfer Require Ground Transfer.
From PTSrk.Combinatory Require NativeCanonicity.
From Pi1Reflection Require Predicate.
Unset Implicit Arguments.
Local Open Scope N_scope.

Inductive expression :=
 | slot (i:nat) | constant (x:N) | plus (x y:expression) | times (x y:expression)
 | difference (x y:expression) | power_two (x:expression)
 | product_below (limit body:expression).

Fixpoint value (e:expression)(v:valuation) : N :=
 match e with
 | slot i=>v i | constant x=>x | plus a b=>value a v+value b v
 | times a b=>value a v*value b v | difference a b=>value a v-value b v
 | power_two a=>2^(value a v)
 | product_below bound body=>fold_right N.mul 1
   (map(fun i=>value body(extend_valuation (N.of_nat i)v))(seq 0(N.to_nat(value bound v))))
 end.

Fixpoint arithmetic t (f:nat->expression) :=
 match t with Var i=>f i | Fn0 _=>constant 0
 | Fn1 O a=>plus (constant 1)(arithmetic a f)
 | Fn1 (S O) a=>power_two(arithmetic a f) | Fn1 _ _=>constant 0
 | Fn2 O a b=>plus(arithmetic a f)(arithmetic b f)
 | Fn2 (S O) a b=>times(arithmetic a f)(arithmetic b f) | Fn2 _ _ _=>constant 0 end.

Lemma arithmetic_ok t f v :
 value (arithmetic t f)v=term_denote(fun i=>value(f i)v)t.
Proof.
 induction t as [i|c|[|[|c]] a ih|[|[|c]] a ih b jh];cbn [arithmetic value term_denote arithmetic_fn1 arithmetic_fn2];
 try reflexivity;rewrite ?ih,?jh;try reflexivity;lia.
Qed.
Definition is_zero a := difference (constant 1) a.
Definition at_most a b := is_zero(difference a b).
Definition equal a b := times(at_most a b)(at_most b a).
Definition bit (b:bool):N := if b then 1 else 0.
Lemma order_ok a b v :value(at_most a b)v=bit(N.leb(value a v)(value b v)).
Proof. unfold at_most,is_zero;cbn [value];destruct(N.leb_spec0 (value a v)(value b v));unfold bit;lia. Qed.
Lemma equality_ok a b v:value(equal a b)v=bit(N.eqb(value a v)(value b v)).
Proof. unfold equal;cbn [value];rewrite !order_ok.
 destruct(N.leb_spec0 (value a v)(value b v)),(N.leb_spec0 (value b v)(value a v)),
 (N.eqb_spec (value a v)(value b v));cbn;lia. Qed.

Definition lower i := match i with O=>constant 0 | S j=>slot j end.
Fixpoint compile p :=
 let t:=fun a=>arithmetic a slot in
 match p with
 | Eq a b=>equal(t a)(t b) | Rel1 _ a=>equal(t a)(constant 0)
 | Rel2 O a b=>at_most(t a)(t b)
 | Rel2 (S O) a b=>equal(plus(constant 1)(t a))(t b)
 | Rel2 _ a b=>equal(power_two(t a))(t b)
 | Rel3 O a b c=>equal(plus(t a)(t b))(t c)
 | Rel3 _ a b c=>equal(times(t a)(t b))(t c)
 | Imp a b=>at_most(compile a)(compile b)
 | Not a=>is_zero(compile a)
 | All (Imp (Rel2 O (Var O) bound) q)=>
   product_below(plus(constant 1)(arithmetic bound lower))(compile q)
 | All _=>constant 0 end.

Lemma bits_product xs f b (agree:forall i:nat,f i=bit(b i)):
 fold_right N.mul 1(map f xs)=bit(forallb b xs).
Proof. induction xs as [|i xs ih];[reflexivity|cbn [map fold_right forallb];rewrite agree,ih].
 destruct(b i),(forallb b xs);reflexivity. Qed.
Lemma scaled p (within:bounded p):forall v,value(compile p)v=bit(Predicate.characteristic p v).
Proof.
 induction within as [a b|r a|r a b|r a b c|p bound ih|p q bp ih bq jh|t p unused bp ih];intro v.
 - cbn [compile Predicate.characteristic];rewrite equality_ok,!arithmetic_ok;reflexivity.
 - cbn [compile Predicate.characteristic];rewrite equality_ok,arithmetic_ok;reflexivity.
 - destruct r as [|[|r]];cbn [compile Predicate.characteristic];rewrite ?order_ok,?equality_ok;
   cbn [value];rewrite !arithmetic_ok;try reflexivity;now rewrite N.add_1_l.
 - destruct r;cbn [compile Predicate.characteristic];rewrite equality_ok;cbn [value];rewrite !arithmetic_ok;reflexivity.
 - cbn [compile Predicate.characteristic];unfold is_zero;cbn [value];rewrite ih;destruct(Predicate.characteristic p v);reflexivity.
 - cbn [compile Predicate.characteristic];rewrite order_ok,ih,jh;destruct(Predicate.characteristic p v),(Predicate.characteristic q v);reflexivity.
 - cbn [compile Predicate.characteristic value];rewrite arithmetic_ok.
   rewrite (term_denote_ext (fun i=>value(lower i)v) (extend_valuation 0 v) t ltac:(intros [|i];reflexivity)).
   rewrite N.add_1_l,N2Nat.inj_succ;apply bits_product;intro i;apply ih.
Qed.
Theorem equation p (within:bounded p) v:
 value(compile p)v=1 <-> predicate_arithmetic_denote v p.
Proof. rewrite scaled by exact within;rewrite <-(Predicate.correct p within).
 destruct(Predicate.characteristic p v);cbn;intuition discriminate. Qed.

(** A uniform consequence of an arbitrary closed PTS inhabitant, even when
    the matrix uses all three arithmetic graphs and nested bounded quantifiers. *)
Theorem from_inhabitant (classic:h_classical) m b xs q
 (bounds:bounded q)(legal:formula_wf TPred q=true)(scope:scoped(length xs)q=true)
 (term:Transfer.closed_at(Transfer.classifier(Ground.sentence xs q)m b)):
 value(compile q)(Ground.assignment xs)=1.
Proof.
 rewrite equation by exact bounds;apply classic;intro bad.
 destruct term as [t typed]. exact(NativeCanonicity.NativeCanonicity.void_empty _
   (@Ground.application classic m b xs q bounds legal scope bad t typed)).
Qed.
Print Assumptions equation.
Print Assumptions from_inhabitant.
