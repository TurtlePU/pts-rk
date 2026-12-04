(** Compare both recursive classifier selections with the actual domain and
    product at the principal occurrence. No equality of proof keys is needed. *)
From Stdlib Require Import List.
From ManuscriptFinalApplication Require Ports Head Parts Price AtSite Install.
From ManuscriptFinalChildStrong Require Carry.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptWholePair Require Schema Walk Request.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptSourceWrites Require FormationWrite ApplicationWrite ApplicationBridge.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation tr:=Schema.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation app:=SubjectTags.application_case.
Local Arguments Parts.numeral {G e a b w}.
Local Arguments Parts.next {G e a b w}.
Local Arguments Parts.nat_rank {G e a b w}.
Local Arguments Parts.maximum {G e a b w}.
Local Arguments Head.chosen {G e a w k x m}.
Local Arguments Ports.writing {G e v a b fn key T g}.
Local Arguments Ports.selection {G e v a b fn key T g}.
Local Arguments Ports.key_price {G e v a b fn key T g}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Section Node.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(tr e)(e 1)c v))
 (site:Walk.site G e c v app a b).
Variables w:env. Variables A la B lb cp F r cq T g:term.
Context (rows:Parts.data G e a b w)(left:Head.leaf G e a w false A la)(right:Head.leaf G e a w true B lb)
 (fn:Ports.port G e v a b true cp F r)(arg:Ports.port G e v a b false cq T g).
Theorem at_base base (old:le G(v 21)base)(fc:le G cp base)(ac:le G cq base)
 (fee:le G(ArithmeticTermTowerBounds.iterate 256 base)(v 22)):derives G(Request.result v).
Proof.
 pose(orig:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(dn:=CaseContext.number _ _ _ _ _(SelectedNode.premises(AtSite.large world site))).
 pose(n:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ orig(Parts.numeral rows)dn).
 pose(ds:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.successor _ _ _ n)(Parts.next rows)).
 pose(p:=Head.product _ _ _ _ _ _ _ _ _ world rows left right).
 pose(fnEq:=FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world dn (Ports.selection fn)p).
 pose(argEq:=FormationChoice.compare _ _ _ _ _ _ _ _ _ _ _ world dn (Ports.selection arg)(Head.chosen left)).
 eapply(Install.at_children world asked site(w 0)(w 2)(w 3) A B cp cq(w 4)(w 5)(w 8)base
  ds(Head.chosen left)(Head.chosen right)
  (and_intro _ _ _ (Parts.nat_rank rows false)(and_intro _ _ _(Parts.nat_rank rows true)(Parts.maximum rows)))).
 - exact(FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ fnEq)(and_right _ _ _ fnEq)(Ports.writing fn)).
 - exact(FormationWrite.at_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ argEq)(and_right _ _ _ argEq)(Ports.writing arg)).
 - exact old.
 - exact fc.
 - exact ac.
 - exact fee.
Qed.
End Node.
Theorem write G e c v a b w A la B lb cp F r cq T g (world:Schema.world G e)(asked:derives G(Request.inputs(tr e)(e 1)c v))
 (site:Walk.site G e c v app a b)(rows:Parts.data G e a b w)(left:Head.leaf G e a w false A la)(right:Head.leaf G e a w true B lb)
 (fn:Ports.port G e v a b true cp F r)(arg:Ports.port G e v a b false cq T g):derives G(Request.result v).
Proof.
 pose(pay:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ asked)))).
 do 5 apply and_right in pay.
 pose(room:=Price.select G(v 21)cp cq(v 22)(and_left _ _ _ pay)(Ports.key_price fn)(Ports.key_price arg)).
 eapply(Price.read _ _ _ _ _ _ room);intros J f m base old fc ac fee.
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req;rewrite Schema.result_ren.
 exact(at_base(Schema.move _ _ _ _ m world)req(Carry.site _ _ _ _ _ _ _ _ _ m site)
  (act f w)(rn f A)(rn f la)(rn f B)(rn f lb)(rn f cp)(rn f F)(rn f r)(rn f cq)(rn f T)(rn f g)
  (Parts.moved _ _ _ _ _ _ _ m rows)(Head.move _ _ _ _ _ _ _ _ _ m left)(Head.move _ _ _ _ _ _ _ _ _ m right)
  (Ports.move _ _ _ _ _ _ _ _ _ _ _ m fn)(Ports.move _ _ _ _ _ _ _ _ _ _ _ m arg)base old fc ac fee).
Qed.
Print Assumptions write.
