(** Recover both actual child erasures, even when either recursive certificate
    ends in a conversion. Charge their values and the ax_pi write separately. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Fees Write Install Erased.
From ManuscriptFinalChildStrong Require Carry.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptMeasuredBinder Require Projection.
From ManuscriptSourceTyping Require FormationSites PhysicalWrites.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticSuccessorDeductions ArithmeticExponentLaws.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation op:=SubjectTags.product_case.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.bounded_vars {G W R V H p d C s T x l k a b}.
Definition canonical (a v:env):=And(Eq(v 9)(TypingProgram.sort(a 11)))(Eq(v 10)Zero).
Lemma canonical_ren a v f:rename_formula f(canonical a v)=canonical(act f a)(act f v).
Proof. unfold canonical,TypingProgram.sort;cbn[rename_formula rename_term];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.

Section Node.
Context {G e c v a b} (world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b)(guard:Main.guard G e v).
Let w:=t e 0.
Let z:=it 128 w.
Let bill:=it 32 z.
Let source:=Fees.width world.
Let carrier:=transitive _ _ _ _ source(ArithmeticTermTowerBounds.increasing 128 G w).
Let left:=SelectedNode.tag_rows site 0 _ eq_refl.
Let right:=SelectedNode.tag_rows site 1 _ eq_refl.

Let fields:=Projection.small G(t e 20)(t e 21)a(SelectedNode.premises _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site).
Lemma charge x y (ex:derives G(fact(v 18)(Succ(v 17)) Code[a 2;b 9;x]))
 (ey:derives G(fact(v 18)(Succ(v 17)) Code[Succ(a 2);b 11;y]))
 (xb:le G x bill)(yb:le G y bill)(same:derives G(canonical a v)):derives G(Request.result v).
Proof.
 pose(up:=ArithmeticTermTowerBounds.increasing 32 G z).
 pose(cap:=Fees.tag G w).
 destruct(Fees.contexts world asked guard)as [D E].
 eapply(Install.product _ _ _ _ _ _ bill x y world asked site ex ey).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]].
   all: cbn [FormationSites.product_regs nth].
   + exact(transitive _ _ _ _ (fields 2 ltac:(lia))(transitive _ _ _ _ carrier up)).
   + exact(transitive _ _ _ _ D up).
   + exact(transitive _ _ _ _ E up).
   + exact(transitive _ _ _ _ (fields 6 ltac:(lia))(transitive _ _ _ _ carrier up)).
   + exact(transitive _ _ _ _ (fields 7 ltac:(lia))(transitive _ _ _ _ carrier up)).
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 left)(transitive _ _ _ _ cap up)).
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 right)(transitive _ _ _ _ cap up)).
   + exact(transitive _ _ _ _ (fields 8 ltac:(lia))(transitive _ _ _ _ carrier up)).
   + exact(transitive _ _ _ _ (fields 9 ltac:(lia))(transitive _ _ _ _ carrier up)).
   + exact(transitive _ _ _ _ (fields 10 ltac:(lia))(transitive _ _ _ _ carrier up)).
   + exact(transitive _ _ _ _ (fields 11 ltac:(lia))(transitive _ _ _ _ carrier up)).
   + exact xb.
   + exact yb.
   + destruct i;apply zero.
 - unfold bill,z,PhysicalWrites.width;rewrite <-ArithmeticTermTowerBounds.iterate_add.
   exact(Fees.room world asked 256 160 ltac:(lia)).
 - exact(symmetry _ _ _(and_left _ _ _ same)).
 - exact(symmetry _ _ _(and_right _ _ _ same)).
Qed.

Definition pick (family:bool) D E q F j Z
 (ty:derives G(GradeInduction.typed(v 17)(v 18)(if family then Succ(a 2) else a 2)D E q
    (if family then b 11 else b 9)F j))
 (use:forall J f,mv G J f->forall x,le J x(it 32(rn f z))->
  derives J(fact(rn f(v 18))(Succ(rn f(v 17))) Code[rn f(if family then Succ(a 2) else a 2);rn f(if family then b 11 else b 9);x])->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(bank:=Write.banks asked).
 eapply(Erased.select G z(v 15)(v 16)(v 17)(v 18)_ D E q _ F j Z
  (and_left _ _ _ bank)(and_left _ _ _(and_right _ _ _ bank))ty).
 - destruct family.
   + eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(fields 2 ltac:(lia))|].
     eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact source|].
     eapply transitive;[apply ArithmeticExponentLaws.lower|]. change(le G(it 1 w)(it 128 w));apply ArithmeticTermTowerBounds.height_monotone;lia.
   + exact(transitive _ _ _ _(fields 2 ltac:(lia))carrier).
 - destruct family; eapply transitive;[|exact(Fees.tag G w)| |exact(Fees.tag G w)];
   first[exact(Workspace.field _ _ _ _ _ 1 right)|exact(Workspace.field _ _ _ _ _ 1 left)].
 - exact(transitive _ _ _ _(Fees.room world asked 290 128 ltac:(lia))(Main.raw_room _ _ _ guard)).
 - exact(transitive _ _ _ _(Fees.room world asked 290 128 ltac:(lia))(Write.six_room asked)).
 - exact use.
Defined.
End Node.
Print Assumptions charge.
