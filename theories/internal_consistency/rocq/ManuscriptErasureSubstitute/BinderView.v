(** The two binding Code clauses share the same pattern of recursive calls.
    A product's left input is physically inside its rank-annotation spine. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticArgumentPruning ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites.
From ManuscriptErasureSubstitute Require FullNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition shape (p:bool):=if p then epi else elam.
Definition domain (p:bool)(a:nat->term):=if p then a 3 else a 1.
Definition body (p:bool)(a:nat->term):=if p then a 4 else a 2.
Definition erased_domain (p:bool)(a:nat->term):=if p then a 9 else a 3.
Definition erased_body (p:bool)(a:nat->term):=if p then a 10 else a 4.
Definition node (p:bool)(a:nat->term) x y:=if p then prod(a 1)(a 2)x y else lam x y.
Lemma node_ren p a x y f:rn f(node p a x y)=node p(acted f a)(rn f x)(rn f y).
Proof. destruct p;unfold node,prod,ap,lam,sort,acted;repeat first[rewrite ArithmeticBinaryConstructors.binary_rename|
 rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Lemma domain_ren p a f:rn f(domain p a)=domain p(acted f a).
Proof. destruct p;reflexivity. Qed.
Lemma body_ren p a f:rn f(body p a)=body p(acted f a).
Proof. destruct p;reflexivity. Qed.
Lemma erased_domain_ren p a f:rn f(erased_domain p a)=erased_domain p(acted f a).
Proof. destruct p;reflexivity. Qed.
Lemma erased_body_ren p a f:rn f(erased_body p a)=erased_body p(acted f a).
Proof. destruct p;reflexivity. Qed.
Lemma smaller G p a d (eq:derives G(Eq(full(shape p)a)d)):
 derives G(And(Le(Succ(domain p a))d)(Le(Succ(body p a))d)).
Proof.
 apply and_intro;eapply right_equality;[exact eq| |exact eq|].
 - destruct p;[eapply transitive;[apply ArithmeticBinaryConstructors.second_bound|
   apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]|apply ArithmeticBinaryConstructors.first_bound].
 - destruct p;apply ArithmeticBinaryConstructors.second_bound.
Qed.
Theorem inspect G p W R k u a z Z (M:derives G(model W R(Succ W)))(s:derives G(sub W R k u(full(shape p)a)z))
 (go:forall J f A B v,moves G J f->derives J(Eq(rn f z)(node p(acted f a)A B))->
 derives J(shifted(rn f W)(rn f R)(rn f u)v)->
 derives J(sub(rn f W)(rn f R)(rn f k)(rn f u)(domain p(acted f a))A)->
 derives J(sub(rn f W)(rn f R)(Succ(rn f k))v(body p(acted f a))B)->derives J(rename_formula f Z)):derives G Z.
Proof. destruct p.
 - exact(FullNodes.product G W R k u(a 1)(a 2)(a 3)(a 4)z Z M s go).
 - exact(FullNodes.inspect G ArithmeticBinaryConstructors.LamNode W R k u(a 1)(a 2)z Z M s go).
Qed.
Lemma kids G V H W R p a n (eq:derives G(Eq(a 0)(Succ n)))(site:sites G V R(Succ W)H(shape p)a):
 derives G(And(erases V H(Succ n)(domain p a)(erased_domain p a))
 (erases V H(Succ(Succ n))(body p a)(erased_body p a))).
Proof.
 apply and_intro;destruct p;eapply transport_input;[exact eq|apply eq_reflexivity|exact(fst site 0 _ _ eq_refl)|
 exact eq|apply eq_reflexivity|exact(fst site 0 _ _ eq_refl)|
 apply ArithmeticEquality.successor,eq|apply eq_reflexivity|exact(fst site 1 _ _ eq_refl)|
 apply ArithmeticEquality.successor,eq|apply eq_reflexivity|exact(fst site 1 _ _ eq_refl)].
Qed.
