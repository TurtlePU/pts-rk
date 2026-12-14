(** Compactification by bounded induction on the original six-rule
    certificate number. The old width bounds the quantified label only
    inside the induction formula; it is absent from the receiving price. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptCompactLabels Require Price Replay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row:=CertificateLabels.row.
Local Abbreviation modl:=CertificateLabels.model.
Local Abbreviation rn:=rename_term.
Definition models(e:env):=And(modl(e 0)(e 1))(modl(e 2)(e 3)).
Lemma models_sub e:subst_formula e(models Var)=models e.
Proof. unfold models,CertificateLabels.model;cbn [subst_formula];
 rewrite !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma models_ren e f:rename_formula f(models e)=models(act f e).
Proof. rewrite <-(models_sub e),ArithmeticFormulaActions.rename_subst_formula,models_sub;reflexivity. Qed.
Definition task (e:env)c h:=Imp(row(e 0)(e 1)c h)(Replay.result(e 2)(e 3)c h).
Definition schema (_:bool):=task(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma matrix b e c v:instance 1 schema b e c v=task e c(v 0).
Proof. unfold instance,schema,task,CertificateLabels.row;cbn [subst_formula];rewrite fact_subst,Replay.result_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task,Replay.result;repeat first [apply fact_bounded|apply bounded_and|apply bounded_imp|constructor]. Qed.
Lemma step G e c h (M:derives G(models e))(I:derives G(past(both 1 schema)e c))
 (L:derives G(row(e 0)(e 1)c h)):derives G(Replay.result(e 2)(e 3)c h).
Proof.
 eapply(LabelViews.inspect _ _ _ _ _ _ (and_left _ _ _ M)L);intros k J f a move C H kids.
 rewrite Replay.result_ren;eapply Replay.transport;[exact C|exact H|].
 pose proof(move _ M)as models';rewrite models_ren in models'.
 apply Replay.node;[exact(and_right _ _ _ models')|].
 intros i p u edge;pose(old:=kids _ _ _ edge).
 pose proof(move _ I)as history;rewrite past_ren in history.
 pose(strict:=right_equality _ _ _ _ C(Price.strict J k a i p u edge)).
 pose proof(BoundedWalk.child J 1 schema true (act f e)(rn f c)p(fun _=>u)history strict
 (fun _ _=>Workspace.field _ _ _ _ _ 1 old))as ih;rewrite matrix in ih;exact(imp_elim _ _ _ ih old).
Qed.
Lemma advance G e c b (M:derives G(subst_formula e(models Var)))(I:derives G(past(both 1 schema)e c)):
 derives G(instance 1 schema b e c Var).
Proof. rewrite matrix,models_sub in *;apply imp_intro;apply step;[apply under;exact M|apply under;exact I|apply here]. Qed.
Theorem reconstruct G V H X Y c h (donor:derives G(modl V H))(receiver:derives G(modl X Y))
 (old:derives G(row V H c h)):derives G(Replay.result X Y c h).
Proof.
 pose(e:=fun i=>nth i[V;H;X;Y]Zero).
 assert(M:derives G(subst_formula e(models Var)))by(rewrite models_sub;exact(and_intro _ _ _ donor receiver)).
 pose(all:=BoundedWalk.all 1 schema(models Var)small advance G e M).
 pose proof(all_elim _ _ c all)as at_c;rewrite prop_inst in at_c.
 pose proof(BoundedWalk.read G 1 schema true e c(fun _=>h)at_c(fun _ _=>Workspace.field _ _ _ _ _ 1 old))as r.
 rewrite matrix in r;exact(imp_elim _ _ _ r old).
Qed.
Theorem price G V H c h (donor:derives G(modl V H))(old:derives G(row V H c h)):
 derives G(Storage.paid c h).
Proof. exact(and_left _ _ _(reconstruct G V H V H c h donor donor old)). Qed.
Theorem copy G V H X Y z c h (donor:derives G(modl V H))(receiver:derives G(modl X Y))
 (cap:derives G(Le c z))(room:derives G(Le(Price.width z)X))(old:derives G(row V H c h)):
 derives G(row X Y c h).
Proof. exact(imp_elim _ _ _(and_right _ _ _(reconstruct _ _ _ _ _ _ _ donor receiver old))
 (transitive _ _ _ _(Price.mono _ _ _ cap)room)). Qed.
Theorem at_30 G V H X Y z c h (donor:derives G(modl V H))(receiver:derives G(modl X Y))
 (cap:derives G(Le c z))(room:derives G(Le(ArithmeticTermTowerBounds.iterate 30 z)X))(old:derives G(row V H c h)):
 derives G(row X Y c h).
Proof. exact(copy G V H X Y z c h donor receiver cap(transitive _ _ _ _(Price.tower G z)room)old). Qed.
Print Assumptions reconstruct.
Print Assumptions price.
Print Assumptions copy.
Print Assumptions at_30.
