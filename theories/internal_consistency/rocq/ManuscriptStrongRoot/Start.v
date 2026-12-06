(** Prepare the root request for the strengthened physical induction. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalRoot Require Digit Prefix Ceiling.
From ManuscriptFinalWalk Require Telescope.
From ManuscriptWholePair Require Schema Request.
From ManuscriptWholeRoot Require Writer.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFaithfulMeasured Require Empty.
From ManuscriptFormationGraph Require CutCodomain.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticDecoration Require TagPackets RuleStorage Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require HeadFacts.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation empty := HeadFacts.empty.

Theorem prepare G e tags z R H K c t T x l v u
 (M : Writer.models G e tags z R H K)
 (tree : derives G (Writer.original e c t T)) (pos : derives G (Writer.position e c))
 (wire : derives G (TagPackets.ready_formula (e 0) tags c x l))
 (chosen : derives G (Writer.selected e tags c T v))
 (digit : derives G (Request.stage e c u))
 (fee : le G (Workspace.price (Storage.ceiling (e 0))) u) (up : le G u z) :
 let a := Ceiling.registers e z R H K u t T x l v in
 let env := Ceiling.env_for e tags z R H K in
 (Schema.world G env * Schema.fit G env a * derives G (Request.inputs e tags c a) *
  derives G (Telescope.account (e 0) (a 6) (a 7) (a 8)) *
  le G (a 22) (a 15) * (forall i, 15<=i<21 -> le G (a i) (env 0)))%type.
Proof.
 intros a env. destruct M as [entry cmp mark tagsM raw six labels].
 pose(src:=and_left _ _ _(and_left _ _ _ entry)).
 pose(oldwidth:=Formation.original_width _ _ _(and_left _ _ _ entry)
   (and_left _ _ _(and_right _ _ _(and_right _ _ _ entry)))).
 pose(croot:=Digit.below _ _ _ _ _ entry tree pos).
 pose(empty_small:=transitive _ _ _ _
   (snd(fst(CutCodomain.label_fields _ _ _ _ _ _ _ _ tree))) oldwidth).
 pose(paid:=Telescope.start G (e 0) empty_small).
 pose(b:=Storage.ceiling(e 0)).
 pose(large:=transitive _ _ _ _ fee up).
 pose(bz:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b) large).
 pose(wb:=RuleStorage.carrier G(e 0)).
 pose(fit:=Ceiling.fits G e tags z R H K c u t T x l v tree wire chosen oldwidth bz up).
 pose(d0:=Prefix.zero_at _ _ _ _ _ _ _ _ _ _ src tagsM tree(and_left _ _ _ wire)).
 pose(cx:=Prefix.telescope G z R H b six large).
 pose(empty_wf:=Empty.empty G e tags(e 20)(e 21)z R z H(nc 0)empty empty src).
 assert (req:derives G(Request.inputs e tags c a)).
 { apply and_intro;[exact(and_intro _ _ _ tree(and_intro _ _ _ pos(and_left _ _ _ wire)))|].
   apply and_intro;[exact(and_intro _ _ _(and_left _ _ _ chosen)
    (and_intro _ _ _(and_left _ _ _(and_right _ _ _ chosen))
     (transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ chosen))croot)))|].
   apply and_intro;[exact(and_intro _ _ _ d0(and_intro _ _ _ cx empty_wf))|].
   apply and_intro;[exact(and_intro _ _ _ raw(and_intro _ _ _ six labels))|].
   unfold Request.funds. repeat apply and_intro;first[exact digit|apply reflexive|
      exact(transitive _ _ _ _ empty_small wb)|exact up|exact fee|exact(transitive _ _ _ _ wb bz)]. }
 split;[|intros i hi;apply fit;lia]. exact (((((Agreement.Trace G e tags entry cmp tagsM,fit),req),paid),up)).
Qed.
Print Assumptions prepare.
