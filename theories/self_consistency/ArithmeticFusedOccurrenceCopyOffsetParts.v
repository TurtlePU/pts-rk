(** At a nonleaf output, a de Bruijn offset has precisely the same
    constructor at the input. Its two witnessed offsets share the
    amount, with successor cutoff only in a binder body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTreeDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticOffsetShiftProgram ArithmeticOffsetShiftNodeView
 ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetVariableShape ArithmeticShiftVariableShape.
Module ArithmeticFusedOccurrenceCopyOffsetParts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation shift:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation model:=ArithmeticOffsetShiftProgram.model.
Definition parts (inside outside:mode) U W k amount t b x y:=
 match inside,outside with
 |PiNode,PiNode|LamNode,LamNode|AppNode,AppNode=>And(shift U(Succ W)k amount t x)(shift U(Succ W)(next inside k)amount b y)
 |_,_=>Bot end.
Theorem nodes G inside outside W R U k amount t b x y (M:derives G(model W R(Succ W)U(Succ W)))
 (H:derives G(shift U(Succ W)k amount(binary(tag inside)t b)(binary(tag outside)x y))):
 derives G(parts inside outside U W k amount t b x y).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 W);[|exact (ArithmeticOffsetShiftNodeView.node_view G inside W R(Succ W)U k amount t b(binary(tag outside)x y)M H)].
 unfold raise;match goal with |-derives (?A::?K) _=>pose proof (here K A) as data end.
 pose proof (and_left _ _ _ data) as E;unfold up in E;rewrite binary_rename in E.
 destruct inside,outside;try solve [eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
 all:unfold parts;cbn [rename_formula];rewrite !ArithmeticOffsetShiftProgram.fact_rename.
 all:apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact data]|eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact data]];
 repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;first[eapply binary_first;exact E|eapply binary_second;exact E]].
Qed.
Theorem leaf G (var:bool) q W R U k amount c x y (M:derives G(model W R(Succ W)U(Succ W)))
 (H:derives G(shift U(Succ W)k amount(unary(if var then TVar else TSort)c)(binary(tag q)x y))):derives G Bot.
Proof.
 destruct var.
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 W);[|exact (ArithmeticOffsetVariableShape.variable_view G W R U k amount c(binary(tag q)x y)M H)].
   match goal with |-derives (?A::?K) _=>pose proof (here K A) as E end;unfold ArithmeticShiftVariableShape.point,up in E;rewrite binary_rename in E.
   destruct q;solve [eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
 - pose (E:=ArithmeticOffsetShiftCoherenceOperations.sort_value G W R(Succ W)U k amount c(binary(tag q)x y)M H).
   destruct q;solve [eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Qed.
End ArithmeticFusedOccurrenceCopyOffsetParts.
Print Assumptions ArithmeticFusedOccurrenceCopyOffsetParts.nodes.
Print Assumptions ArithmeticFusedOccurrenceCopyOffsetParts.leaf.
