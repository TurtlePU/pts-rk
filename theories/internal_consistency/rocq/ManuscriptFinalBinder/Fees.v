(** Widths used for the two binder clauses, measured at the source trace. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Schema Walk Request.
From ManuscriptFinalBinder Require Write.
From ManuscriptFinalWalk Require Main Telescope.
From ManuscriptFinalRoot Require ContextRoom.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets Storage SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma tag G W : le G(Storage.ceiling W)(it 128 W).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Storage.ceiling(Var 0)) G (fun _=>W) W (fun _=>reflexive G W))as b.
 rewrite TagPackets.ceiling_sub in b;eapply transitive;[exact b|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Section Site.
Context {G e c v} (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v)).
Let entry:=Agreement.entry _ _ _ world.
Let src:=and_left _ _ _ asked.
Definition width:=Formation.original_width _ _ _ (and_left _ _ _ entry)(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
Definition horizon:=PhysicalOccurrence.below_root G(t e 20)(t e 8)c
  (Workspace.field _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ entry)))))
  (Workspace.field _ _ _ _ _ 0(and_left _ _ _ src))(and_left _ _ _(and_right _ _ _ src)).
Definition stage:=ContextRoom.stage _ _ _ _ entry horizon(and_left _ _ _(Write.funds asked)).
Lemma room i j (cost:i+j<=512):le G(it i(it j(t e 0)))(v 22).
Proof. rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact cost|exact stage]. Qed.
Lemma contexts(safe:Main.guard G e v):
 (le G(v 7)(it 128(t e 0))*le G(v 8)(it 128(t e 0)))%type.
Proof.
 pose(pre:=and_left _ _ _(and_right _ _ _(and_right _ _ _ asked))).
 destruct(Telescope.funds _ _ _ _ _ (Main.account _ _ _ safe)(transitive _ _ _ _
   (Workspace.field _ _ _ _ _ 1(and_left _ _ _ pre))width))as [D E].
 pose(up:=Telescope.ceiling_bound G(t e 0));split;eapply transitive;eassumption.
Qed.
End Site.
Print Assumptions room.
Print Assumptions contexts.
