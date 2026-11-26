(** The innermost copied original application consumes either a
    surviving marked variable or exactly the shifted physical operand.
    In the latter case its genuine original lookup is at the same
    numeral as the actual copy cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticCallBounds ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticPrefixVariableSyntax ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction
 ArithmeticParallelHistorySortAgreement ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineTerminal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation var:=(unary TVar).
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation decl:=ArithmeticFusedOccurrenceCopySpineDeclaration.decl. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation sel:=ArithmeticSelectedStampLeaves.ready.
Definition atom t:=exists_block 1 t(Eq(up 1 t)(var(Var 0))).
Definition retained t b l:=And(atom t)(Eq b l).
Definition selected X n D cb k y m f U uf ul:=And(picked cb k f)(And(Le(Succ k)n)(And(raw(syntax_table(obs X))(Succ(syntax_bound(obs X)))Lookup[D;k;U])(And(Eq uf y)(Eq ul m)))).
Definition outcome X n D cb k y m f l U uf ul:=Or(retained uf ul l)(selected X n D cb k y m f U uf ul).
Lemma atom_ren t g:rename_formula g(atom t)=atom(rn g t).
Proof. unfold atom;rewrite block_rename;cbn [rename_formula];rewrite up_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma outcome_ren X n D cb k y m f l U uf ul g:rename_formula g(outcome X n D cb k y m f l U uf ul)=outcome(ren g X)(rn g n)(rn g D)(rr g cb)(rn g k)(rn g y)(rn g m)(rn g f)(rn g l)(rn g U)(rn g uf)(rn g ul).
Proof. unfold outcome,selected,retained;cbn [rename_formula];rewrite atom_ren,ArithmeticFusedOccurrenceCopyChoice.picked_ren,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition variable G t c(E:derives G(Eq t(var c))):derives G(atom t).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 1 t _ (fun _=>c));[intros;eapply right_equality;[apply symmetry;exact E|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]|].
 cbn [subst_formula];rewrite assign_up;exact E. Defined.
Theorem at_variable G X n D cb k y m f l U uf ul c i(R:derives G(sel X))(M:derives G(cm cb))(C:derives G(cp cb k y m f l uf ul))
 (e:derives G(Eq f(var c)))(N:derives G(raw(syntax_table(obs X))(Succ(syntax_bound(obs X)))Natural[c;i]))(S:derives G(Le(Succ i)n))(L:derives G(raw(syntax_table(obs X))(Succ(syntax_bound(obs X)))Lookup[D;i;U])):
 derives G(outcome X n D cb k y m f l U uf ul).
Proof.
 assert(v:derives G(cp cb k y m(var c)l uf ul))by(apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact C]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact C]];repeat first[split|exact tt|apply eq_reflexivity|exact e]).
 eapply(ArithmeticOccurrenceVariableAction.copy G cb k y m c l uf ul _ M v);intros J g mv;split;[intros z ez el|intros num ey em];rewrite outcome_ren.
 - apply or_left,and_intro;[exact(variable _ _ _ ez)|exact el].
 - pose proof(mv _ M)as table;rewrite ArithmeticOccurrenceCopyDescent.models_ren in table;pose proof(mv _ R)as checked;rewrite ArithmeticSelectedStampLeaves.ready_ren in checked.
   pose proof(mv _ N)as original;rewrite ArithmeticCheckerFacts.fact_rename in original;pose proof(mv _ L)as looked;rewrite ArithmeticCheckerFacts.fact_rename in looked.
   pose(eq:=ArithmeticParallelHistorySortAgreement.number J(syntax_bound(obs(ren g X)))(syntax_table(obs(ren g X)))(rn g(cb 0))(rn g(cb 1))(rn g c)(rn g c)(rn g i)(rn g k)
   (ArithmeticHereditaryNormalSetup.original_model J(obs(ren g X))(and_left _ _ _ checked))(and_left _ _ _ table)(eq_reflexivity J _ )original num).
   pose proof(mv _ e)as ev;cbn [rename_formula]in ev;rewrite ArithmeticArgumentPruning.unary_rename in ev.
   apply or_right,and_intro;[eapply ArithmeticFusedOccurrenceCopyChoice.select;[exact ev|exact num]|apply and_intro;[eapply left_equality;[apply successor;exact eq|exact(mv _ S)]|apply and_intro]].
   + eapply ArithmeticFactTransport.transport;[|exact looked];repeat first[split|exact tt|apply eq_reflexivity|exact eq].
   + apply and_intro;assumption.
Qed.
Theorem at_leaf G X n D cb k y m f l U uf ul(R:derives G(sel X))(M:derives G(cm cb))(C:derives G(cp cb k y m f l uf ul))(D0:derives G(decl X n D f U)):derives G(outcome X n D cb k y m f l U uf ul).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D0];unfold raise;rewrite outcome_ren;set(g:=fun i=>2+i).
 match goal with |-derives (?H::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_block 2 G(normal_bound(obs X))H);pose(p:=here J H)end.
 pose proof(mv _ R)as ok;rewrite ArithmeticSelectedStampLeaves.ready_ren in ok;pose proof(mv _ M)as tb;rewrite ArithmeticOccurrenceCopyDescent.models_ren in tb;pose proof(mv _ C)as cp0;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp0.
 eapply at_variable;[exact ok|exact tb|exact cp0|eapply and_left;exact p|eapply and_left;eapply and_right;exact p|eapply and_left;do 2 eapply and_right;exact p|do 3 eapply and_right;exact p].
Qed.
End ArithmeticFusedOccurrenceCopySpineTerminal.
Print Assumptions ArithmeticFusedOccurrenceCopySpineTerminal.at_leaf.
