(** Install the original binder guard on the small raw board. Lambda uses
    the maximum and its numeral chosen on that board. *)
From Stdlib Require Import List Lia.
From ManuscriptTransportService Require AtSource.
From ManuscriptSignedBinders Require Transport.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptBinderChangeInput Require Inputs.
From ManuscriptChangedBinders Require Funding Window Typed Change.
From ManuscriptChangedDomain Require Guards.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFormationOperator Require Carriers Side.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationEquality Require Joint.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptSourceTypingCases Require Grade.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation t := Query.trace.
Local Abbreviation ext := (binary GExtend).
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation occ G e d D s x := (Agreement.occurrence G (t e) (e 2) d D s x).

Definition ports G e lo b a p q u := forall g k, ManuscriptBinderSources.Intake.physical G (e 0) (e 1) lo b
   (ManuscriptBinderSources.Fields.regs b a g k) p q u.

Lemma move_ports G J f e lo b a p q u (m : mv G J f) (s : ports G e lo b a p q u) :
 ports J (act f e) (rn f lo) b (act f a) (rn f p) (rn f q) (rn f u).
Proof.
  intros g k; destruct (s Zero Zero) as [dom domains bodies family]; destruct b; constructor; try exact tt.
  all: first [
    let H := fresh in
    first [pose proof (m _ dom) as H | fail]; rewrite fact_rename in H; cbn [map] in H;
    rewrite ArithmeticTypedSourceApplicationRules.ej_rename,ArithmeticArgumentPruning.unary_rename in H; exact H
  | let H := fresh in pose proof (m _ family) as H; rewrite fact_rename in H; cbn [map] in H;
    rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in H; exact H
  | let H := fresh in first [pose proof (m _ domains) as H | fail]; unfold Joint.sides in H; cbn [rename_formula] in H;
    rewrite !Side.moved,!ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename in H; exact H
  | let H := fresh in pose proof (m _ bodies) as H; unfold Joint.sides in H; cbn [rename_formula] in H;
    rewrite !Side.moved,!ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename in H;
    destruct b || idtac; cbn [ManuscriptBinderSources.Intake.type_of] in H; rewrite ?ArithmeticArgumentPruning.unary_rename in H; exact H].
Qed.

Definition normalized G (e:env) b a lo Z := forall J f, mv G J f -> forall S g k,
 derives J (model (Funding.source (rn f lo)) S (Succ(Funding.source (rn f lo)))) ->
 ManuscriptChangedDomain.Guards.source J (Funding.source (rn f lo)) S (ManuscriptBinderSources.Fields.regs b (act f a) g k) ->
 derives J (rename_formula f Z).

Lemma normalize G e b a lo Z (w : Fold.world G e)
 (guard : derives G (RuleGraph.guard (e 0) (e 1) (ManuscriptBinderSources.Fields.op b) a))
 (low : le G (e 0) lo) (use : normalized G e b a lo Z) : derives G Z.
Proof.
  pose (raw := Fold.old _ _ w).
  destruct b.
  - eapply (Supply.open_one Supply.raw G (Funding.source lo) Zero Zero).
    intros J f m S fee dst; rewrite Funding.source_ren in dst.
    pose proof (m _ guard) as gd; rewrite Generic.guards in gd.
    pose proof (m _ raw) as src; rewrite model_rename in src.
    apply (use J f m S (rn f (a 13)) (rn f (a 12)) dst).
    apply (ManuscriptBinderSources.Fields.product_source J _ S (act f a)).
    eapply Carriers.guards; [exact src|exact dst| |exact gd].
    exact (transitive _ _ _ _ (m _ low) (ArithmeticTermTowerBounds.increasing 512 _ _)).
  - destruct (ManuscriptBinderSources.Intake.ranks _ _ _ _ guard) as [i j].
    eapply (ManuscriptSourceTypingCases.Grade.choose G lo (a 11) (a 12) _ (transitive _ _ _ _ i low) (transitive _ _ _ _ j low)).
    intros J f m S k g dst mx num.
    pose proof (m _ guard) as gd; rewrite Generic.guards in gd.
    pose proof (m _ raw) as src; rewrite model_rename in src.
    apply (use J f m S g k dst).
    apply (ManuscriptBinderSources.Fields.lambda_source J _ S (act f a) g k); [|exact num|exact mx].
    eapply Carriers.guards; [exact src|exact dst| |exact gd].
    exact (transitive _ _ _ _ (m _ low) (ArithmeticTermTowerBounds.increasing 512 _ _)).
Qed.

Theorem from_ports (agree : AtSource.agreement) G b e a p q u lo lhs rhs
 (data : Transport.inputs G b e a p q u)
 (old : occ G e (a 3) (ext (a 1) (a 4)) (Transport.subject b a) lhs)
 (changed : occ G e (a 3) (ext (a 1) (a 5)) (Transport.subject b a) rhs)
 (low : le G (e 0) lo) (room : le G (Funding.middle lo) (t e 0))
 (all : ports G e lo b a p q u) : derives G (Eq lhs rhs).
Proof.
  destruct data as [[[[w gd] size] located] kids].
  eapply (normalize _ _ _ _ _ _ w gd low); intros J f m S g k dst norm.
  pose (world := Fold.move _ _ _ _ m w).
  pose (trace := Fold.trace _ _ world).
  pose (raw := Fold.old _ _ world).
  pose (site := move_ports _ _ _ _ _ _ _ _ _ _ m all g k).
  pose proof (m _ gd) as guard; rewrite Generic.guards in guard.
  pose proof (m _ size) as root; cbn [rename_formula] in root; rewrite Transport.root_ren in root.
  pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m old) as l.
  pose proof (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m changed) as r.
  rewrite ArithmeticBinaryConstructors.binary_rename,Transport.subject_ren in l,r.
  pose proof (m _ room) as big; cbn [rename_formula] in big; rewrite Funding.middle_ren in big.
  set (v := ManuscriptBinderSources.Fields.regs b (act f a) g k).
  set (cap := ManuscriptBinderChangeInput.Inputs.clock b (act f a) (rn f p) (rn f q) (rn f u)).
  assert (bound : le J (Transport.root b (act f a) (rn f p) (rn f q) (rn f u)) ((act f e) 0)).
  { rewrite (Fold.source_width _ _ world).
    eapply transitive; [exact root|].
    exact (Payment.within _ _ _ _ _ 0 (and_left _ _ _ (and_left _ _ _ (and_right _ _ _
           (and_left _ _ _ (Agreement.entry _ _ _ trace)))) )). }
  pose (clock := transitive _ _ _ _ (Walk.levels J 0 4 cap ltac:(lia))
    (transitive _ _ _ _ (Window.wrap J (RuleGraph.label (ManuscriptBinderSources.Fields.op b) (act f a))
      (RuleGraph.key (ManuscriptBinderSources.Fields.op b) (act f a)) (Transport.keys b (rn f p) (rn f q) (rn f u))) root)).
  pose (domains := ManuscriptBinderSources.Intake.domains _ _ _ _ _ _ _ _ _ site).
  pose (body := and_right _ _ _ (ManuscriptBinderSources.Intake.bodies _ _ _ _ _ _ _ _ _ site)).
  destruct b.
  - exact (AtSource.from_saved agree _ _ _ _ _ v _ _ cap _ _ _ _ trace l r big clock
     (ManuscriptBinderChangeInput.Inputs.product_family _ _ _ _ _ _ _ _ _ _ _ raw dst guard (m _ low) bound norm site)
     (and_left _ _ _ domains) (and_right _ _ _ domains) body).
  - exact (AtSource.from_saved agree _ _ _ _ _ v _ _ cap _ _ _ _ trace l r big clock
     (ManuscriptBinderChangeInput.Inputs.lambda_body _ _ _ _ _ _ _ _ _ _ _ raw dst guard (m _ low) bound norm site)
     (and_left _ _ _ domains) (and_right _ _ _ domains) body).
Qed.
Print Assumptions from_ports.
