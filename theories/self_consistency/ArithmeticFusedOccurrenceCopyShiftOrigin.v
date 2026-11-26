(** Reconstruct the original ranked children of an offset at a literal
    nonleaf destination. The two offsets and the two original rank rows
    all refer to these same child terms, with their actual label tree. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticOffsetShiftProgram ArithmeticFusedOccurrenceCopyOffsetParts ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shift:=ArithmeticOffsetShiftProgram.fact. Local Abbreviation model:=ArithmeticOffsetShiftProgram.model.
Definition ranked q b:=match q with LamNode=>Binder true|PiNode=>Binder false|AppNode=>Application b end.
Theorem at_node G p O Y U d n t l g h k amount outer x y X
 (M:derives G(model_at p))(D:derives G(entry p d n t l g h))(Z:derives G(model O Y(Succ O)U(Succ O)))
 (H:derives G(shift U(Succ O)k amount t(binary(tag outer)x y)))
 (go:forall K f old s,ext G K f->let a:=ranked outer old in
 derives K(Eq(s 1)(rn f n))->derives K(Eq(source a s)(rn f t))->derives K(Eq(stamp a s)(rn f l))->
 data K a(ren f p)s->derives K(shift(rn f U)(Succ(rn f O))(rn f k)(rn f amount)(s 2)(rn f x))->
 derives K(shift(rn f U)(Succ(rn f O))(next outer(rn f k))(rn f amount)(s 3)(rn f y))->derives K(rename_formula f X)):derives G X.
Proof.
 eapply (invert G p d n t l g h X M D);intros K f mv q s room ed en et el eg eh tests inputs.
 pose proof(mv _ Z) as m;rewrite ArithmeticOffsetShiftProgram.model_rename in m.
 pose proof(mv _ H) as c;rewrite ArithmeticOffsetShiftProgram.fact_rename,binary_rename in c.
 assert (cp:derives K(shift(rn f U)(Succ(rn f O))(rn f k)(rn f amount)(source q s)(binary(tag outer)(rn f x)(rn f y)))).
 { eapply ArithmeticFactTransport.transport;[|exact c];repeat first[split|apply eq_reflexivity|apply symmetry;exact et|exact tt]. }
 destruct q as [bit|bit|bit].
 - apply false_elim;eapply (ArithmeticFusedOccurrenceCopyOffsetParts.leaf K bit outer(rn f O)(rn f Y)(rn f U)(rn f k)(rn f amount)(s 2)(rn f x)(rn f y));[exact m|destruct bit;exact cp].
 - pose(q:=node(Binder bit)).
   assert (v:derives K(ArithmeticFusedOccurrenceCopyOffsetParts.parts q outer(rn f U)(rn f O)(rn f k)(rn f amount)(s 2)(s 3)(rn f x)(rn f y))) by
   (eapply ArithmeticFusedOccurrenceCopyOffsetParts.nodes;[exact m|destruct bit;exact cp]).
   destruct bit,outer;try solve[apply false_elim;exact v].
   all:eapply (go K f false s mv);[exact en|exact et|exact el|exact inputs|eapply and_left;exact v|eapply and_right;exact v].
 - pose(q:=node(Application bit)).
   assert (v:derives K(ArithmeticFusedOccurrenceCopyOffsetParts.parts q outer(rn f U)(rn f O)(rn f k)(rn f amount)(s 2)(s 3)(rn f x)(rn f y))) by
   (eapply ArithmeticFusedOccurrenceCopyOffsetParts.nodes;[exact m|destruct bit;exact cp]).
   destruct outer;try solve[apply false_elim;exact v];eapply (go K f bit s mv);[exact en|exact et|exact el|exact inputs|eapply and_left;exact v|eapply and_right;exact v].
Qed.
End ArithmeticFusedOccurrenceCopyShiftOrigin.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftOrigin.at_node.
