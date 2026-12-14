From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From UniformLogic Require Branch.
From Robinson Require Import FiniteFold.
From RankSep Require Export Logic.
Import FirstOrder FunctionalSyntax ListNotations.
Lemma left C H p q:seq C H(meet p q)->seq C H p.
Proof. intros d n e;exact(conjunction_left _ _ _ _ (d n e)). Qed.
Lemma right C H p q:seq C H(meet p q)->seq C H q.
Proof. intros d n e;exact(conjunction_right _ _ _ _ (d n e)). Qed.
Lemma pair C H p q:seq C H p->seq C H q->seq C H(meet p q).
Proof. intros d z n e;apply conjunction_intro;[apply d|apply z]. Qed.
Lemma hpair C H p q:seq C H p->seq C H q->seq C H(andH p q).
Proof. intros d z n e;apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under,d]|apply under,z]. Qed.
Lemma hleft C H p q:seq C H(andH p q)->seq C H p.
Proof. intros d n e;apply classical,implication_intro;eapply implication_elim;[apply under,d|].
 apply implication_intro,implication_intro;eapply implication_elim;[apply under,under,here_rule|apply under,here_rule]. Qed.
Lemma hright C H p q:seq C H(andH p q)->seq C H q.
Proof. intros d n e;apply classical,implication_intro;eapply implication_elim;[apply under,d|].
 apply implication_intro,under,here_rule. Qed.
Lemma cases C H p q:seq C(p::H)q->seq C(no p::H)q->seq C H q.
Proof. intros x y n e;exact(UniformLogic.Branch.cases _ _ _ (x n e)(y n e)). Qed.
Lemma falseE C H p:seq C H bot->seq C H p.
Proof. intros h n e;apply source_ex_falso,h. Qed.
Lemma weak C H J p(inc:forall q,In q H->In q J):seq C H p->seq C J p.
Proof. intros d n e;eapply weakening;[exact(d n e)|intros F Hf;apply in_map_iff in Hf as [q[<- h]];apply in_map,inc,h]. Qed.
Ltac inherited src:=eapply weak;[|exact src];simpl;intuition congruence.
Ltac openw i P :=eapply (open_at _ _ i P);[reflexivity| |].
Lemma supply C H {n} (e:nat->term n) G p (rule:seq C H p)
 (actual:Forall (fun t=>derives G(read C e t)) H):derives G(read C e p).
Proof. revert p rule;induction actual;intros.
 - exact(weakening _ _ (rule n e) G(fun F f=>False_ind _ f)).
 - exact(implication_elim _ _ _ _ (IHactual _ (introA C _ _ _ rule)) H).
Qed.
