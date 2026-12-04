(** Recover the same compact proof, its physical output wires and the size of
    each of the three substitution results in one witness context. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticTermTowerBounds ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPassCertificateCost Require Double Rewrite.
From ManuscriptReachSetup Require Models.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedDeletion Require Pick Physical Ledger Leaves.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation moves:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition assign (a:env) T i:=match i with 15=>T|_=>a i end.
Record result G p a T d h S q:Type:=Result{
 receiver:Models.receiver G p;
 paired:derives G(Pick.pair p(assign a T)q);
 classifier:derives G(Layout.cut p(a 11)(a 8)T);
 table:derives G(Rewrite.table(Ledger.width d h)S);
 trace:derives G(Rewrite.row(Ledger.width d h)S(Ledger.payload d h)(a 10)(a 5)q);
 key_bound:le G q(Double.ceiling(Ledger.height d h));
 full_bound:le G(a 13)(Ledger.payload d h);
 marks_bound:le G(a 14)(Ledger.payload d h);
 classifier_bound:le G T(Ledger.payload d h)}.
Theorem from_cuts G W R V H L K CW CR k a tail d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))(shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (sizes:Ledger.inputs G a d h)
 (use:forall J f,moves G J f->forall p S q,result J p(act f a)(rn f(a 15))(rn f d)(rn f h)S q->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(cs:=and_left _ _ _ cuts);pose(rest:=and_right _ _ _ cuts).
 pose(cm:=and_left _ _ _ rest);pose(ct:=and_right _ _ _ rest).
 destruct sizes as [ak af am bk bf bm bt].
 pose(s:=Cut.accepted _ _ _ _ _ _ _ _ _ raw cs af bf).
 pose(l:=Cut.accepted _ _ _ _ _ _ _ _ _ raw cm am bm).
 pose(t:=Cut.accepted _ _ _ _ _ _ _ _ _ raw ct af bt).
 eapply(Ledger.with_table G d h Z);intros J f m S M.
 pose proof(m _ body)as b;rewrite Computation.old_body_ren in b.
 pose proof(m _ operand)as u;rewrite Computation.old_operand_ren in u.
 pose proof(m _ cuts)as rows;rewrite Computation.old_cuts_ren in rows.
 pose proof(m _ raw)as rw;rewrite model_rename in rw.
 pose proof(m _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose(bill:=Ledger.budget J(act f a)(rn f d)(rn f h)S(Ledger.move _ _ _ _ _ _ m(Ledger.Inputs _ _ _ _ ak af am bk bf bm bt))M).
 eapply(Physical.from_cuts J _ _ _ _ _ _ _ _ k(act f a)(rn f tail)_ _ _ _ _ _ _
  (Models.move _ _ _ _ _ _ _ _ _ m source)b u rw(and_left _ _ _ rows)(and_left _ _ _(and_right _ _ _ rows))
  (and_right _ _ _(and_right _ _ _ rows))key(m _ s)(m _ l)(m _ t)bill).
 intros I g mv p q recv pair cls tr bound;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use I _ (Supply.join _ _ _ _ _ m mv)p(rn g S)q);constructor.
 - exact recv.
 - unfold Pick.pair,assign,mapped in pair|-*;rewrite !rename_term_comp in pair;exact pair.
 - unfold mapped in cls;rewrite !rename_term_comp in cls;exact cls.
 - pose proof(mv _ M)as tab;rewrite Rewrite.table_ren,Ledger.width_ren,!rename_term_comp in tab;exact tab.
 - unfold mapped in tr;rewrite Ledger.width_ren in tr;cbn [rn Ledger.payload Ledger.cut_height Double.ceiling Double.score]in tr;
   rewrite !rename_term_comp in tr;exact tr.
 - cbn [rn Ledger.cut_height Double.score] in bound;rewrite !rename_term_comp in bound;exact bound.
 - exact(Supply.join _ _ _ _ _ m mv _ s).
 - exact(Supply.join _ _ _ _ _ m mv _ l).
 - exact(Supply.join _ _ _ _ _ m mv _ t).
Qed.
Print Assumptions from_cuts.
