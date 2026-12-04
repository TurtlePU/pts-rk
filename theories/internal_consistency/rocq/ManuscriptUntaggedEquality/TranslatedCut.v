(** The fixed endpoint service already covers the translated substitution.
    A single auxiliary shift table suffices for all nested original binders. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceCoherence Require ScopedSubstitute Untagged UntaggedRows SubstituteState UntaggedView.
From ManuscriptUntaggedEquality Require Import Sites.
From ManuscriptUntaggedEquality Require Midpoint.
From ManuscriptUntaggedErasure Require Window.
From ManuscriptArithmeticPass Require Workspace RawViews.
From ManuscriptSignedShift Require Allocated.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSerializationBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Definition middle Q:=Workspace.price(UntaggedRows.width Q).
Lemma fee G Q : derives G(Le(ArithmeticSerializationBounds.limit(middle Q))(Midpoint.fee Q)).
Proof.
 set (q:=UntaggedRows.width Q).
 assert (base:derives G(Le q(Window.base Q q))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. }
 pose (room:=ArithmeticTermTowerBounds.monotone 256 G _ _ base).
 pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticSerializationBounds.limit(Var 0))
    G (fun _=>middle Q) (Window.middle Q q) (fun _=>room))as charge.
 rewrite ArithmeticSerializationBounds.limit_subst in charge.
 eapply transitive;[exact charge|apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
Qed.
Lemma raw_room G Q : derives G(Le(middle Q)(Midpoint.fee Q)).
Proof.
 set (q:=UntaggedRows.width Q).
 assert (base:derives G(Le q(Window.base Q q))) by
  (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G _ _ base)
   (ArithmeticTermTowerBounds.increasing 256 G (Window.middle Q q))).
Qed.
Theorem from_rows G Q O Tag W R n k u b y v h l
 (old:derives G(model Q O(Succ Q)))(tags:derives G(Untagged.table(UntaggedRows.width Q)Tag))
 (dst:derives G(model W R(Succ W)))(fits:derives G(Le(Midpoint.fee Q)W))
 (sc:derives G(fact O(Succ Q)Scope[n;u]))(cut:derives G(fact O(Succ Q)Substitute[k;u;b;y]))
 (arg:derives G(Untagged.row(UntaggedRows.width Q)Tag u v))
 (body:derives G(Untagged.row(UntaggedRows.width Q)Tag b h))
 (out:derives G(Untagged.row(UntaggedRows.width Q)Tag y l)):
 derives G(fact R(Succ W)Substitute[k;v;h;l]).
Proof.
 eapply(Allocated.raw_table G (middle Q));intros J f m P small mid.
 rewrite fact_rename. cbn [map].
 pose proof(m _ old)as raw;pose proof(m _ dst)as target;rewrite model_rename in raw,target.
 pose proof(m _ tags)as tag;rewrite UntaggedView.table_ren,SubstituteState.width_ren in tag.
 pose proof(m _ sc)as scope;pose proof(m _ cut)as link;rewrite fact_rename in scope,link.
 pose proof(m _ arg)as a;pose proof(m _ body)as b0;pose proof(m _ out)as o;rewrite UntaggedView.row_ren,SubstituteState.width_ren in a,b0,o.
 pose proof(m _ fits)as cover;cbn[rename_formula]in cover;rewrite Midpoint.fee_ren in cover.
 unfold middle,Workspace.price in mid;rewrite ArithmeticTermTowerBounds.iterate_rename,SubstituteState.width_ren in mid.
 eapply ScopedSubstitute.at_width;[exact raw|exact tag|exact mid|exact target|apply reflexive| | |exact scope|exact link|exact a|exact b0|exact o].
 - exact(transitive _ _ _ _ (raw_room J (rn f Q)) cover).
 - exact(transitive _ _ _ _ (fee J (rn f Q)) cover).
Qed.
Print Assumptions from_rows.
