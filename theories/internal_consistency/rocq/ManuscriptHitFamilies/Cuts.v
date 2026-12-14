(** Keep the erased substitution witness when copying the two physical
    rows from FixedSubstitute into a specified common receiver. *)
From ManuscriptFixedSubstitute Require Endpoint Prices.
From ManuscriptErasureSubstitute Require Import RawWrites Answer AnswerViews.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From AgreementIntegration Require AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R(Succ W)H).

Definition side V H W R n u B T w b :=
 And (erases V H n u w) (And (erases V H (Succ n) B b) (sub W R Zero u B T)).
Lemma side_ren V H W R n u B T w b f : rename_formula f(side V H W R n u B T w b) =
 side (rn f V)(rn f H)(rn f W)(rn f R)(rn f n)(rn f u)(rn f B)(rn f T)(rn f w)(rn f b).
Proof. unfold side;cbn [rename_formula];rewrite !erases_ren,sub_ren;reflexivity. Qed.

Theorem into G z V H W R U P X K n u B T w b
 (v:derives G(Le V z))(r:derives G(Le W z))(old:derives G(raw W R))(joint:derives G(six V H W R))
 (dst:derives G(raw U P))(six_dst:derives G(six X K U P))
 (uw:derives G(Le(it Prices.raw z)U))(xw:derives G(Le(it Prices.six z)X))
 (site:derives G(side V H W R n u B T w b)): derives G(Answer.result U P X K n Zero w b T).
Proof.
 pose(rhs:=and_right _ _ _ site).
 eapply(Endpoint.construct G z V H W R n Zero u w B b T _ v r old joint (zero _ n)
   (and_left _ _ _ site)(and_left _ _ _ rhs)(and_right _ _ _ rhs)).
 intros J f D L t mv raw1 six1 _ cut code;rewrite Answer.result_ren.
 pose proof(mv _ dst)as dm;rewrite model_rename in dm.
 pose proof(mv _ six_dst)as ds;rewrite model_ren in ds.
 pose proof(mv _ uw)as wr;pose proof(mv _ xw)as xr;
 cbn [rename_formula] in wr,xr;rewrite ArithmeticTermTowerBounds.iterate_rename in wr,xr.
 eapply Answer.put.
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wr raw1 dm cut).
 - exact(AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ raw1 dm wr six1 ds xr code).
Qed.
Print Assumptions into.

Lemma read_pair G U P X K n w b T v d Y Z
 (left:derives G(Answer.result U P X K n Zero w b T))
 (right:derives G(Answer.result U P X K n Zero v d Y))
 (use:forall J f, moves G J f->forall x y,
 derives J(sub(rn f U)(rn f P)Zero(rn f w)(rn f b)x)->
 derives J(sub(rn f U)(rn f P)Zero(rn f v)(rn f d)y)->
 derives J(erases(rn f X)(rn f K)(rn f n)(rn f T)x)->
 derives J(erases(rn f X)(rn f K)(rn f n)(rn f Y)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply Answer.read;[exact left|];intros J f x m l cx.
 pose proof(m _ right)as other;rewrite Answer.result_ren in other.
 eapply Answer.read;[exact other|];intros I g y q r cy.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(q _ l)as l';rewrite sub_ren in l'.
 pose proof(q _ cx)as cx';rewrite erases_ren in cx'.
 rewrite !ArithmeticEquality.rename_term_comp in l',cx',r,cy.
 rewrite ?(ArithmeticEquality.rename_term_comp b g f) in l'.
 rewrite ?(ArithmeticEquality.rename_term_comp d g f) in r.
 exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m q)(rn g x)y l' r cx' cy).
Qed.
