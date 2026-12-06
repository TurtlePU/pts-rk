(** Recover the literal changed binder from independently chosen component
    images. The cut graph determines its raised operand, and the offset graph
    determines its two components at their original scope depths. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftNodeView ArithmeticBinaryConstructors
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions ArithmeticOperationLeaves ArithmeticCallArguments
 ArithmeticSubstitutionFunctionality ArithmeticShiftFunctionality ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftProgram.
From ManuscriptCutOffset Require Mixed Actions.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptErasureSubstitute Require FullNodes RawWrites.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation raw e:=(model(e 5)(e 6)(Succ(e 5))).
Local Abbreviation act0 mode e k z:=(CutSpine.act_term mode e k z).
Lemma sort G mode e k z g y (raw0:derives G(raw e))(off:derives G(Actions.physical e))
 (img:derives G(act0 mode e k z(unary TSort g)y)):derives G(Eq y(unary TSort g)).
Proof. destruct mode;[eapply ArithmeticOperationLeaves.substitution_sort_value;[exact raw0|exact img]|
 eapply ArithmeticOffsetShiftCoherenceOperations.sort_value;[exact off|exact img]]. Qed.
Definition tag (lam:bool):=if lam then TLam else TPi.
Definition node (lam:bool):=if lam then ArithmeticBinaryConstructors.LamNode else ArithmeticBinaryConstructors.PiNode.
Section Binders.
Context (G:list formula) (e:env) (lam:bool) (k z l A B C D y:term).
Local Abbreviation tree:=(binary(tag lam)).
Lemma cut (raw0:derives G(raw e))(raised:derives G(row(e 5)(e 6)Shift[Zero;z;l]))
 (left:derives G(act0 true e k z A C))(right:derives G(act0 true e(Succ k)l B D))
 (whole:derives G(act0 true e k z(tree A B)y)):derives G(Eq y(tree C D)).
Proof.
 destruct lam.
 1:eapply(FullNodes.inspect G ArithmeticBinaryConstructors.LamNode (e 5)(e 6)k z A B y _ raw0 whole).
 2:eapply(FullNodes.inspect G ArithmeticBinaryConstructors.PiNode (e 5)(e 6)k z A B y _ raw0 whole).
 all:intros J f x t z' mv head lift dx bt.
 all:pose proof(mv _ raw0)as md;rewrite model_rename in md;
 pose proof(mv _ raised)as sh;rewrite fact_rename in sh;
 pose proof(mv _ left)as dr;pose proof(mv _ right)as br;unfold CutSpine.act_term in dr,br;
 rewrite fact_rename in dr,br;cbn [map rename_term]in sh,dr,br.
 all:pose(eq:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ md lift sh);
 pose(bt':=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq(eq_reflexivity _ _)(eq_reflexivity _ _)bt).
 all:cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename;
 eapply ArithmeticEquality.transitivity;[exact head|apply ArithmeticBinaryConstructors.binary_equal].
 all:eapply ArithmeticSubstitutionFunctionality.substitution_unique;[exact md|first[exact dx|exact bt']|first[exact dr|exact br]].
Qed.
Lemma offset n (old:derives G(model(e 1)(e 2)(Succ(e 1))))(raw0:derives G(raw e))
 (off:derives G(Actions.physical e))(kn:derives G(Le k n))
 (scopeA:derives G(row(e 1)(e 2)Scope[n;A]))(scopeB:derives G(row(e 1)(e 2)Scope[Succ n;B]))
 (raised:derives G(Eq z l))(left:derives G(act0 false e k z A C))(right:derives G(act0 false e(Succ k)l B D))
 (whole:derives G(act0 false e k z(tree A B)y)):derives G(Eq y(tree C D)).
Proof.
 pose(br:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ raised)(eq_reflexivity _ _)(eq_reflexivity _ _)right).
 destruct lam; eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticOffsetShiftNodeView.node_view _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ _ _ _ off whole)|
 |exact(ArithmeticOffsetShiftNodeView.node_view _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ _ _ off whole)].
 all:match goal with |-derives (?T::?K) _=>pose(r:=here K T);pose(mv:=ArithmeticSourceModelWitnesses.under_block 2 G(e 19)T)end.
 all:pose proof(mv _ scopeA)as sa;pose proof(mv _ scopeB)as sb;rewrite fact_rename in sa,sb;
 pose proof(mv _ off)as of0;unfold Actions.physical in of0;rewrite ArithmeticOffsetShiftProgram.model_rename in of0;
 pose proof(mv _ old)as om;pose proof(mv _ raw0)as md;rewrite model_rename in om,md;
 pose proof(mv _ br)as b;pose proof(mv _ left)as d;unfold CutSpine.act_term,ArithmeticOffsetShiftProgram.fact in b,d;
 rewrite fact_rename in b,d;cbn [map rename_term]in b,d,sa,sb.
 all:try unfold ArithmeticQuantifierBlocks.raise;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename;
 eapply ArithmeticEquality.transitivity;[exact(and_left _ _ _ r)|apply ArithmeticBinaryConstructors.binary_equal].
 all:first[exact(Mixed.agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ om md of0 md of0(mv _ kn)sa(and_left _ _ _(and_right _ _ _ r))d)|
 exact(Mixed.agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ om md of0 md of0(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (mv _ kn))sb(and_right _ _ _(and_right _ _ _ r))b)].
Qed.
End Binders.
