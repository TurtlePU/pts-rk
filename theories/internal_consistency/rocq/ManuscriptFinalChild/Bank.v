(** The local bank is supplied by the caller. Only its six table registers
    need an outer capacity check. The remaining fields come from actual rows. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFormationOffer Require Measured.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage RuleStorage.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From SourceInduction Require PacketRows.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation t:=Schema.trace.
Definition layout d C s T x l (a r:env) z i:=nth i
 [d;C;s;T;x;l;r 6;r 7;r 8;a 2;a 4;a 0;a 1;a 3;a 5;r 15;r 16;r 17;r 18;r 19;r 20;r 21;z] Zero.
Definition prefix v tags d C r := Request.prefix v tags(layout d C Zero Zero Zero Zero (fun _=>Zero) r Zero).
Record ready G e d C r z:Type:=Ready {
 telescope:derives G(prefix(t e)(e 1)d C r);
 models:derives G(Request.banks r);
 source_tags:le G(Storage.ceiling(t e 0))(r 21);
 context_terms:le G(r 7)(r 21);
 context_grades:le G(r 8)(r 21);
 ambient_raw:le G(t e 0)(r 15);
 fee:le G(PhysicalWrites.width(r 21))z;
 six_width:le G z(r 17);
 label_width:le G z(r 19);
 tables:forall i,15<=i<21->le G(r i)(e 0)
}.
Local Arguments telescope {G e d C r z}.
Local Arguments fee {G e d C r z}.
Local Arguments six_width {G e d C r z}.
Local Arguments tables {G e d C r z}.
Local Arguments source_tags {G e d C r z}.
Lemma fits G e d C s T x l c a r z (bank:ready G e d C r z)
 (src:le G(t e 20)(t e 0))
 (row:derives G(fact(t e 21)(Succ(t e 20))Tree[c;tj d C s T]))
 (tags:derives G(SubjectTags.row(Storage.ceiling(t e 0))(e 1)c x l))
 (chosen:derives G(Measured.data(Trace.target(t e)(e 1)d C T c)a)):
 Schema.fit G e(layout d C s T x l a r z).
Proof.
 pose(high:=transitive _ _ _ _ (six_width bank)(tables bank 17 ltac:(lia))).
 pose(base:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(r 21))
   (transitive _ _ _ _ (fee bank)high)).
 pose(tagfit:=transitive _ _ _ _(source_tags bank)base).
 pose(W:=transitive _ _ _ _(RuleStorage.carrier G(t e 0))tagfit).
 pose(w:=transitive _ _ _ _ src W).
 pose(tel:=and_left _ _ _(and_right _ _ _(telescope bank))).
 pose(fm:=and_left _ _ _ chosen). pose(raw:=and_left _ _ _ fm).
 pose(num:=and_left _ _ _(and_right _ _ _ fm)).
 pose(cf:=and_left _ _ _(and_right _ _ _(and_right _ _ _ fm))).
 pose(ht:=and_right _ _ _(and_right _ _ _ chosen)).
 pose proof(Workspace.field _ _ _ _ _ 1 row)as lab;cbn[nth]in lab.
 intros i bound;do 23(destruct i as [|i];[unfold layout;cbn[nth];first[
    exact high|exact base|exact(tables bank 15 ltac:(lia))|exact(tables bank 16 ltac:(lia))|exact(tables bank 17 ltac:(lia))|exact(tables bank 18 ltac:(lia))|exact(tables bank 19 ltac:(lia))|exact(tables bank 20 ltac:(lia))|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 tel)(tables bank 17 ltac:(lia)))|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 tel)(tables bank 17 ltac:(lia)))|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 tel)(tables bank 17 ltac:(lia)))|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 raw)W)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 num)W)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 num)W)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 tags)tagfit)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 tags)tagfit)|
    exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 cf)tagfit)|exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 cf)tagfit)|
    exact(transitive _ _ _ _ ht(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 row)w))|solve[eapply transitive;[|exact w];unfold tj,unary in lab;PacketRows.component lab]]|]);lia.
Qed.
Print Assumptions fits.
