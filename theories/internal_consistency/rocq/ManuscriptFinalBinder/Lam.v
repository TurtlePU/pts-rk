(** The original lambda has three physical children. The paired recursion
    visits domain and body. Its intervening family proof selects the
    classifier against which the body and the enclosing product agree. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Body LambdaWrite Under.
From ManuscriptFinalChildStrong Require Read Ports Carry.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptSourceTypingCases Require Grade.
From ManuscriptDomainChoice Require Domain.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation op:=SubjectTags.lambda_case.
Local Abbreviation ext:=(binary GExtend).
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Section Node.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b)(guard:Main.guard G e v).
Theorem with_family z u q B bh (port:Body.live G e v a b z u q)
 (fam:derives G(Domain.rows(t e)(e 1)(a 3)(ext(a 1)(a 4))(a 5)(a 8)(b 9)B bh(a 10))):
 derives G(Request.result v).
Proof.
 pose(nums:=LambdaWrite.numbers site).
 eapply(Grade.choose G(t e 20)(a 9)(a 10)_
  (Workspace.field _ _ _ _ _ 1(and_left _ _ _ nums))(Workspace.field _ _ _ _ _ 1(and_right _ _ _ nums))).
 intros J f m S0 level rank raw maximum number;rewrite Schema.result_ren.
 pose(env:=Schema.move _ _ _ _ m world). pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req.
 pose(seen:=Carry.site _ _ _ _ _ _ _ _ _ m site). pose(safe:=Main.move _ _ _ _ _ m guard).
 pose proof(m _ fam)as selected;unfold Domain.rows in selected;cbn [rename_formula] in selected;
 rewrite Choice.formed_ren,ArithmeticBinaryConstructors.binary_rename in selected;
 unfold Depth.tree in selected;rewrite DepthView.row_ren in selected.
 exact(LambdaWrite.post env req seen safe (rn f z)(act f u)(rn f q)(rn f B)(rn f bh) S0 level rank
  (Body.move _ _ _ _ _ _ _ _ _ _ m port)selected raw maximum number).
Qed.
End Node.
Section Node.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v op a b)(guard:Main.guard G e v).
Theorem from_body z u q (port:Body.live G e v a b z u q):derives G(Request.result v).
Proof.
 eapply(Domain.from_tree G(t e)(e 1)(a 3)(ext(a 1)(a 4))(a 5)(a 8)(b 9)(a 10)_ world
   (SelectedNode.children site 1 ltac:(cbn;lia))(and_right _ _ _(LambdaWrite.numbers site))
   (Body.child_cap _ _ _ _ _ _ 1 ltac:(cbn;lia) world asked site)).
 intros J f m B bh fam;rewrite Schema.result_ren;rewrite ArithmeticBinaryConstructors.binary_rename in fam.
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req.
 exact(with_family (Schema.move _ _ _ _ m world) req (Carry.site _ _ _ _ _ _ _ _ _ m site)(Main.move _ _ _ _ _ m guard)
   (rn f z)(act f u)(rn f q) B bh(Body.move _ _ _ _ _ _ _ _ _ _ m port)fam).
Qed.
End Node.

Theorem write : Main.writer op.
Proof.
 intros G e c v a b world asked site guard calls.
 eapply(Ports.lambda_domain G e c v a b _ world asked site guard calls).
 intros J f m z u q stage high formation paid pair;rewrite Schema.result_ren.
 pose(env:=Schema.move _ _ _ _ m world). pose proof(m _ asked)as next;rewrite Schema.inputs_ren in next.
 pose(seen:=Carry.site _ _ _ _ _ _ _ _ _ m site). pose(safe:=Main.move _ _ _ _ _ m guard).
 pose(service:=Carry.children _ _ _ _ _ _ _ m calls).
 eapply(Under.abstraction env next safe seen service q(u 2)(u 4)_ (and_left _ _ _ pair)).
 intros I g move z' u' q' dg hi sel price rhs;rewrite Schema.result_ren.
 pose proof(move _ next)as last;rewrite Schema.inputs_ren in last.
 rewrite ArithmeticBinaryConstructors.binary_rename in sel;cbn [rename_term] in rhs;
 rewrite !ArithmeticBinaryConstructors.binary_rename in rhs.
 exact(from_body (Schema.move _ _ _ _ move env) last(Carry.site _ _ _ _ _ _ _ _ _ move seen)(Main.move _ _ _ _ _ move safe)
  z' u' q'(Body.Live _ _ _ _ _ _ _ _ dg hi sel price rhs)).
Qed.
Print Assumptions write.
