(** Fixed heights for the Church selectors and for exposing the product
    codomain. All heights are measured from the incoming comparison digit. *)
From Stdlib Require Import Lia.
From ManuscriptUntaggedEquality Require StagePrices SourceRoom.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceSix Require SignedApplication ChurchCongruence.
From AgreementIntegration Require AgreementSelectorPath AgreementSelectorTails AgreementProjectedRows AgreementChurchSelector AgreementOpenAbstraction.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sel:=AgreementChurchSelector.selector.
Local Abbreviation st:=subst_term.
Definition small:=512.
Definition large:=1024.
Definition compared:=4096.
Definition projected:=4864.
Definition shifted:=5504.
Definition graft_raw:=6016.
Definition graft_six:=7168.
Definition opened:=7936.
Definition storage:=7944.

Lemma tiers m k z : AgreementSelectorPath.tier m (it k z)=it(256*m+k)z.
Proof.
 induction m;[reflexivity|]. cbn[AgreementSelectorPath.tier];rewrite IHm.
 unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 f_equal;lia.
Qed.
Lemma closed_sub t (closed:rename_term S t=t) s:st s t=t.
Proof.
 induction t;cbn [rename_term] in closed;cbn [st];try reflexivity.
 - injection closed;lia.
 - injection closed as h;now rewrite IHt.
 - injection closed as h j;now rewrite IHt1,IHt2.
 - injection closed as h j;now rewrite IHt1,IHt2.
 - injection closed as h;now rewrite IHt.
Qed.
Lemma selector_sub s f:st s(sel f)=sel f.
Proof. apply closed_sub,AgreementProjectedRows.side_ren. Qed.
Definition charge full z t:=if full:bool then ChurchCongruence.shell z t else SignedApplication.base z t.
Lemma charge_sub full z t s:st s(charge full z t)=charge full(st s z)(st s t).
Proof. destruct full;[apply StagePrices.shell_sub|apply StagePrices.base_sub]. Qed.
Lemma selector G full f z:derives G(Le(charge full z(sel f))(it(StagePrices.levels full)z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(charge full(Var 0)(sel f))G(fun _=>z)z(fun _=>reflexive _ _))as limit.
 rewrite charge_sub,selector_sub in limit.
 eapply transitive;[exact limit|apply ArithmeticTermTowerBounds.height_monotone;destruct full,f;abstract(vm_compute;lia)].
Qed.
Lemma fresh G full z:
 derives G(Le(charge full z AgreementOpenAbstraction.fresh)(it(StagePrices.levels full)z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(charge full(Var 0)AgreementOpenAbstraction.fresh)
   G(fun _=>z)z(fun _=>reflexive _ _))as limit.
 rewrite charge_sub in limit. eapply transitive;[exact limit|apply ArithmeticTermTowerBounds.height_monotone;destruct full;abstract(vm_compute;lia)].
Qed.
Lemma substitution G z:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target(it small z))(it large z)).
Proof.
 pose (u:=it small z).
 pose proof(ArithmeticTermTowerBounds.expression_bound(ArithmeticRawSubstitutionModelSyntax.target(Var 0))G(fun _=>u)u(fun _=>reflexive _ _))as limit.
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in limit.
 exact(transitive _ _ _ _ limit (StagePrices.advance G small large (ArithmeticTermTowerBounds.height(ArithmeticRawSubstitutionModelSyntax.target(Var 0))) z ltac:(vm_compute;lia))).
Qed.
Print Assumptions selector.
Print Assumptions substitution.
