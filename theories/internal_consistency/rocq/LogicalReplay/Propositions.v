(** These four Hilbert schemes preserve the live diagram and use the exact
    bounded universal introduced by the existing Hw readback. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From UniformLogic Require Branch.
From Algebraic Require Lines.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Abbreviation hyp := here_rule.
Local Abbreviation mp d a := (implication_elim _ _ _ _ d a).

Theorem lk w p q : Lines.valid w (H.Imp p (H.Imp q p)).
Proof. intros j move v f env frame fresh fit;apply implication_intro,implication_intro,under,hyp. Qed.

Theorem ls w p q r : Lines.valid w
 (H.Imp (H.Imp p(H.Imp q r)) (H.Imp (H.Imp p q)(H.Imp p r))).
Proof.
 intros j move v f env frame fresh fit;apply implication_intro,implication_intro,implication_intro.
 eapply implication_elim;[eapply implication_elim;[apply under,under,hyp|apply hyp]|].
 eapply implication_elim;[apply under,hyp|apply hyp].
Qed.

Theorem lc w p q : Lines.valid w (H.Imp (H.Imp(H.Not p)(H.Not q))(H.Imp q p)).
Proof.
 intros j move v f env frame fresh fit;apply implication_intro,implication_intro,classical,implication_intro.
 eapply implication_elim;[eapply implication_elim;[apply under,under,hyp|apply hyp]|apply under,hyp].
Qed.

Local Lemma open_fresh {n} (G:list(formula n)) (p:formula(S n)) :
 In (universal p) G -> derives (map (frename fsucc) G) p.
Proof.
 intro listed. pose proof (hypothesis _ (map(frename fsucc)G) _ (in_map (frename fsucc) G _ listed)) as old.
 pose proof (universal_elim _ _ (frename(weak fsucc)p)(variable fzero) old) as inst.
 now rewrite Branch.open_fresh in inst.
Qed.

Lemma guarded_distribution {n} G (D P Q:formula(S n)) :
 derives G (implication (universal(implication D(implication P Q)))
  (implication (universal(implication D P)) (universal(implication D Q)))).
Proof.
 apply implication_intro,implication_intro,universal_intro,implication_intro.
 eapply implication_elim;[eapply implication_elim;[apply under,open_fresh;now right;left|apply hyp]|].
 eapply implication_elim;[apply under,open_fresh;now left|apply hyp].
Qed.
Theorem all_dist w p q : Lines.valid w
 (H.Imp (H.All(H.Imp p q)) (H.Imp (H.All p)(H.All q))).
Proof. intros j move v f env frame fresh fit;apply guarded_distribution. Qed.

Print Assumptions lk.
Print Assumptions ls.
Print Assumptions lc.
Print Assumptions all_dist.
