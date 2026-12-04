(** The body key pays for the actual inner certificate and its old subject
    and classifier. The link's two output wires and the generated classifier
    retain their separate raw-cut receipts. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews GradeInduction.
From ManuscriptReachRoot Require Layout.
From ManuscriptPricedOneConversion Require Lambda.
From ManuscriptPricedDeletion Require Ledger Leaves.
From ManuscriptRetainedPrice Require Once.
From ManuscriptRetainedSelection Require Charges.
From ManuscriptRetainedRoot Require Cuts Chosen Cost Fund Visit Select.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation Q := Double.ceiling.
Definition shape(a:env)ca cb A b B k:=Eq(a 5)(Lambda.key ca cb A b B k).
Definition answer p(a:env)d h:=Chosen.at_key p(a 0)(a 1)(a 2)(a 13)(a 14)(a 15)(a 9)(Cost.limit d h).
Lemma answer_ren p a d h f:rename_formula f(answer p a d h)=answer(act f p)(act f a)(rn f d)(rn f h).
Proof. apply Chosen.ren. Qed.
Lemma shape_ren a ca cb A b B k f:rename_formula f(shape a ca cb A b B k)=
 shape(act f a)(rn f ca)(rn f cb)(rn f A)(rn f b)(rn f B)(rn f k).
Proof. unfold shape;cbn [rename_formula];rewrite Lambda.key_ren;reflexivity. Qed.

Theorem run G p a ca cb A b B k kind tail d h (site:Fund.data G p a(Cost.reserve d h))
 (oldkey:derives G(shape a ca cb A b B k))(leaf:derives G(Eq k(unary(Leaves.tag kind)tail)))
 (paid:Ledger.inputs G a d h)(out:Cuts.paid G a(Ledger.payload d h)):derives G(answer p a d h).
Proof.
 destruct site as [ambient fixed old tp service fits r21 r22 dst cls].
 pose(trace:=transitive _ _ _ _ (Cost.trace G d h)r21);pose(room:=transitive _ _ _ _ (Cost.key G d h)r22).
 eapply(Visit.inspect G p(Layout.coords a)(Layout.request p a) ca cb A b B k _ fixed old tp service fits oldkey).
 intros J f mv v coords slots data reached;rewrite answer_ren.
 pose proof(mv _ ambient)as fund;rewrite ArithmeticFormulaActions.rename_subst_formula in fund.
 pose proof(mv _ old)as six;rewrite TypingViews.model_ren in six.
 pose proof(mv _ leaf)as lk;cbn [rename_formula]in lk;rewrite ArithmeticArgumentPruning.unary_rename in lk.
 pose(physical:=transitivity _ _ _ _ (slots 5 ltac:(lia))lk).
 destruct paid as [op full mark parent subject label family].
 pose(size:=left_equality _ _ _ _ (symmetry _ _ _ (coords 0 ltac:(lia)))(mv _ parent)).
 pose(field:=fun i (ok:i<6)=>transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
   (GradeInduction.child_code J CAbstraction[v 3;v 4;v 5;v 6;v 7;v 8]i ok))size).
 pose(w:=act f(Layout.request p a)).
 assert(caps:Charges.source J v w(rn f d)(rn f h)) by
  (constructor;[exact(mv _ full)|exact(mv _ mark)|exact(mv _ op)|exact(field 3 ltac:(lia))|
   exact(field 4 ltac:(lia))|exact(field 5 ltac:(lia))|exact(mv _ label)]).
 destruct out as [sx sy st].
 assert(wires:derives J(Select.wires w(rn f d)(rn f h))) by
  exact(and_intro _ _ _ (mv _ sx)(and_intro _ _ _ (mv _ sy)(mv _ st))).
 pose(key:=Select.from_packet J(act f p)v w kind(rn f tail)(rn f d)(rn f h)fund six data reached physical
  caps wires(mv _ trace)(mv _ room)).
 exact(Chosen.grade _ _ _ _ _ _ _ _ _ _ _ (coords 6 ltac:(lia))key).
Qed.
Print Assumptions run.
