(** Install the signed application on the very banks which hold its two child
    packets. The fixed allowance covers the compacting writes and proof key. *)
From Stdlib Require Import List Lia.
From ManuscriptOuterSubject Require Join.
From ManuscriptPricedSubject Require Prefix.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptPricedErasure Require Price Erasure.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptCompactGuards Require Guards.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation Q:=Double.ceiling.
Definition bill b:=Q(Prefix.height(Price.height b)b).
Lemma bound G b:le G(bill b)(it 384 b).
Proof.
 pose(q:=bill(Var 0)).
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound q G (fun _=>b)b(fun _=>reflexive _ _))|].
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma node G b t u (T:le G t b)(U:le G u b):le G(ap t u)(it 384 b).
Proof.
 pose(a:=fun i=>if Nat.eqb i 0 then t else u).
 pose(q:=ap(Var 0)(Var 1)).
 assert(fit:forall i,le G(a i)b)by(intros [|i];[exact T|exact U]).
 pose proof(ArithmeticTermTowerBounds.expression_bound q G a b fit)as stmt.
 unfold q in stmt;rewrite ArithmeticContextInsertionSyntax.binary_subst in stmt at 1.
 eapply transitive;[exact stmt|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Local Ltac carried m v:=pose proof(m _ v)as h; unfold Evidence.rows in h;cbn [rename_formula]in h;
 rewrite !fact_rename in h;exact h.
Section Application.
Variables (G:list formula)(W R V H n f g u v z b es et x y p s t q:term).
Context (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (op:derives G(Evidence.rows V H es n f g x y p))(arg:derives G(Evidence.rows V H et n u v s t q))
 (depth:le G n b)(f0:le G f b)(g0:le G g b)(u0:le G u b)(v0:le G v b)
 (ep:le G es b)(eq0:le G et b)(fee:le G(it 674 b)z)(wr:le G z W)(vr:le G z V).
Local Abbreviation a0 h:=(and_left _ _ _ h).
Local Abbreviation a1 h:=(and_left _ _ _(and_right _ _ _ h)).
Local Abbreviation a2 h:=(and_left _ _ _(and_right _ _ _(and_right _ _ _ h))).
Local Abbreviation a3 h:=(and_right _ _ _(and_right _ _ _(and_right _ _ _ h))).
Theorem at_rows:derives G(Evidence.packet V H z n(ap f u)(ap g v)).
Proof.
 pose(ceil:=ArithmeticTermTowerBounds.increasing 2 G b).
 pose(b0:=it 384 b).
 pose(fits:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 384 674 ltac:(lia) G b)fee).
 pose(get:=ManuscriptOuterSubject.Join.construct G W R V H n f u g v x s y t p q (Price.height b)b b0 raw six
 (a0 op)(a0 arg)(a1 op)(a1 arg)(a2 op)(a2 arg)
 (Erasure.bound _ _ _ _ _ _ _ _ _ raw six(a0 arg)(transitive _ _ _ _ u0 ceil))
 (Erasure.bound _ _ _ _ _ _ _ _ _ raw six(a1 op)(transitive _ _ _ _ g0 ceil))
 (transitive _ _ _ _(a3 op)(transitive _ _ _ _ ep ceil))(transitive _ _ _ _(a3 arg)(transitive _ _ _ _ eq0 ceil))
 (transitive _ _ _ _ fee wr)(transitive _ _ _ _ fee vr)
 (transitive _ _ _ _ depth(ArithmeticTermTowerBounds.increasing 384 G b))
 (node _ _ _ _ f0 u0)(node _ _ _ _ g0 v0)(bound G b)).
 eapply(Endpoint.open_answer _ _ _ _ _ _ _ _ (and_right _ _ _(and_right _ _ _ get))).
 intros J k m key paid signed;rewrite Evidence.moved.
 eapply Evidence.put;[| |exact signed|].
 - pose proof(m _ (and_left _ _ _ get))as l;unfold ErasureFunctionViews.erases in l;rewrite fact_rename in l;exact l.
 - pose proof(m _ (and_left _ _ _(and_right _ _ _ get)))as r;unfold ErasureFunctionViews.erases in r;rewrite fact_rename in r;exact r.
 - exact(transitive _ _ _ _ paid(m _ (transitive _ _ _ _ (bound G b)fits))).
Qed.
End Application.
Print Assumptions at_rows.
