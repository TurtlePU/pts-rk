(** Reconstruct the priced inputs of each actual erasure clause. No Shift
    or decoded-rank field is estimated by the width of its model. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticShiftPolynomial ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptPricedErasure Require Price Ranks.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation level:=Storage.steps.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation base:=Price.height.
Local Abbreviation old W R := (model W R(Succ W)).
Local Abbreviation num W R a i := (fact R(Succ W)Natural[a;i]).
Local Abbreviation var := (unary TVar).

Definition outer s:=match s with esort=>TSort|evar=>TVar|epi=>TPi|elam=>TLam|eapp=>TApp end.
Definition payload s (a:nat->term):=match s with esort|evar=>a 1
 |epi=>pair_term(TypingProgram.ap(TypingProgram.ap(TypingProgram.sort(a 1))(TypingProgram.sort(a 2)))(a 3))(a 4)
 |elam|eapp=>pair_term(a 1)(a 2) end.
Lemma head s a:full s a=unary(outer s)(payload s a).
Proof. destruct s;reflexivity. Qed.
Lemma payload_ren s a f:rename_term f(payload s a)=payload s(acted f a).
Proof. destruct s;cbn [payload];unfold TypingProgram.ap,TypingProgram.sort;repeat first
 [rewrite ArithmeticCallSyntax.pair_rename|rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Definition regs(xs:list term)i:=nth i xs Zero.
Definition prices(xs:list nat)i:=nth i xs 0.
Local Ltac defaults:=intros i;destruct i as [|[|[|[|i]]]];cbn [regs prices nth];first[assumption|destruct i;apply zero|apply zero].
Lemma rank G W R a i b d (M:derives G(old W R))(l:derives G(num W R a i))(r:derives G(num W R b(TypingProgram.plus3 i)))
 (bound:le G a(Q d)):le G b(Q(level 13 d)).
Proof.
 pose(first:=Price.bound G(fun _=>0)(Price.unary0 TVar(Price.slot 0))(fun _=>a)d(fun _=>bound)).
 pose(next:=Ranks.advance 3 G W R a i b(level 10 d) M l r first).
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact next].
Qed.
Local Lemma lambda G d b (paid:le G b(Q(base d))):le G(TypingProgram.lam TypingProgram.dummy b)(Q(base(Succ d))).
Proof.
 exact(Price.all_fields G d (fun _=>0) Price.abs0 (fun _=>b) (fun _=>paid) ltac:(vm_compute;lia)).
Qed.
Local Lemma application G d x y (left:le G x(Q(base d)))(right:le G y(Q(base d))):
 le G(TypingProgram.ap x y)(Q(base(Succ d))).
Proof. apply(Price.all_fields G d (fun _=>0)(Price.app0(Price.slot 0)(Price.slot 1))(regs[x;y]));
 [defaults|vm_compute;lia]. Qed.
Local Lemma universe G d a (paid:le G a(Q(level 13(base d)))):
 le G(TypingProgram.universe a)(Q(base(Succ d))).
Proof. exact(Price.all_fields G d (fun _=>13) Price.universe0 (fun _=>a)(fun _=>paid)ltac:(vm_compute;lia)). Qed.
Local Lemma product G W R d a b t u x y (M:derives G(old W R))
 (left_rank:le G a(Q(level 13(base d))))(right_rank:le G b(Q(level 13(base d))))
 (domain:le G t(Q(base d)))(body:le G u(Q(base d)))
 (left:derives G(fact R(Succ W)Shift[Zero;t;x]))(right:derives G(fact R(Succ W)Shift[Zero;TypingProgram.lam TypingProgram.dummy u;y])):
 le G(TypingProgram.pi_code a b x y)(Q(base(Succ d))).
Proof.
 pose(bound:=Price.bound G(fun _=>0)Price.abs0(fun _=>u)(base d)(fun _=>body)).
 pose(hi:=S(Price.cost(fun _=>0)Price.abs0)).
 assert(l:le G x(Q(level 1(base d)))) by exact(Nested.square _ _ _ _ domain(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ M left)).
 assert(r:le G y(Q(level hi(base d)))) by exact(Nested.square _ _ _ _ bound(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ M right)).
 apply(Price.all_fields G d(prices[13;13;1;hi])Price.pi0(regs[a;b;x;y]));[defaults|unfold hi;vm_compute;lia].
Qed.
Local Ltac component :=
 first [apply reflexive|lazymatch goal with |-derives ?G(Le ?l(pair_term ?x ?y))=>
 first[eapply transitive with(t:=x);[component|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
 eapply transitive with(t:=y);[component|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]] end].
Theorem from_sites G W R V H s a d (M:derives G(old W R))(site:sites G V R(Succ W)H s a)
 (inside:le G(payload s a)(Q d))
 (child:forall n t y,derives G(erases V H n t y)->le G t(Q d)->le G y(Q(base d))):
 le G(raw s a)(Q(base(Succ d))).
Proof.
 destruct site as [rec original];destruct s.
 - apply universe;eapply(rank G W R _ _ _ (base d) M (original 0 _ _ eq_refl)(original 1 _ _ eq_refl)).
   eapply transitive;[exact inside|apply Double.mono,Price.below].
 - apply(Price.all_fields G d (fun _=>0)(Price.unary0 TVar(Price.slot 0))(fun _=>a 1));[|vm_compute;lia].
   intro;eapply transitive;[exact inside|apply Double.mono,Price.below].
 - assert(at_input:forall i,1<=i<=4->le G(a i)(Q d)).
   { intros [|[|[|[|[|i]]]]] lg;try lia. all:eapply transitive;[|exact inside];
     cbv beta iota delta [payload TypingProgram.ap TypingProgram.sort unary binary];component. }
   eapply(product G W R d _ _ _ _ _ _ M).
   + eapply(rank G W R _ _ _ (base d) M (original 0 _ _ eq_refl)(original 2 _ _ eq_refl)).
     eapply transitive;[apply at_input;lia|apply Double.mono,Price.below].
   + eapply(rank G W R _ _ _ (base d) M (original 1 _ _ eq_refl)(original 3 _ _ eq_refl)).
     eapply transitive;[apply at_input;lia|apply Double.mono,Price.below].
   + apply(child _ _ _ (rec 0 _ _ eq_refl)),at_input;lia.
   + apply(child _ _ _ (rec 1 _ _ eq_refl)),at_input;lia.
   + exact(original 4 _ _ eq_refl).
   + exact(original 5 _ _ eq_refl).
 - apply lambda;apply(child _ _ _ (rec 1 _ _ eq_refl)).
   eapply transitive;[|exact inside];cbn [payload];component.
 - apply application;[apply(child _ _ _ (rec 0 _ _ eq_refl))|apply(child _ _ _ (rec 1 _ _ eq_refl))].
   all:eapply transitive;[|exact inside];cbn [payload];component.
Qed.
Print Assumptions rank.
Print Assumptions from_sites.
