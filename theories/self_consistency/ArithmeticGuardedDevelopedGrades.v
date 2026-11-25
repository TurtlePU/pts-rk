(** Compare the domain before the codomain, so both latter readings
    are taken in the same extended context. Optional component edges
    may keep either component literally unchanged. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder ArithmeticSuperdevelopmentTriangleNode
 ArithmeticProjectedRawInput ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations ArithmeticGuardedDevelopedNormals
 ArithmeticGreedyProductGrades ArithmeticGreedyBetaInterfaces ArithmeticBinaryConstructors.
Module ArithmeticGuardedDevelopedGrades.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation opt:=ArithmeticSuperdevelopmentBinder.observed.
Local Abbreviation read0:=ArithmeticGreedyProductGrades.reading. Local Abbreviation model0:=ArithmeticCheckerFacts.model.
Local Abbreviation extend:=(binary GExtend).
Theorem optional G P Q p q C R V H n D x y u v us vs du dv k j L K
 (r:derives G(model0 C R (Succ C)))(su:derives G(ArithmeticSuperdevelopment.model V R (Succ C)H))(scope:sc G n x)(e:derives G(opt V H n x y))
 (a:read0 G P p n D x u us du k L)(b:read0 G Q q n D y v vs dv j K):derives G(And(Eq u v)(Eq du dv)).
Proof.
 eapply (ArithmeticFusedSymbolicHeadStore.fresh G (Add n x));intros J f s m ready.
 pose proof(m _ e)as e1;rewrite ArithmeticSuperdevelopmentBinder.observed_rename in e1.
 pose proof(m _ r)as r1;rewrite ArithmeticCheckerFacts.model_rename in r1;pose proof(m _ su)as s1;rewrite ArithmeticSuperdevelopment.model_rename in s1.
 pose (x0:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope).
 assert (d:derives J (ArithmeticFusedSymbolicHeadStore.step s (rename_term f n)(rename_term f x)(rename_term f y))).
 { eapply or_elim;[exact e1| |].
 - eapply ArithmeticSuperdevelopmentTriangleNode.output;[apply here|apply under;eapply ArithmeticFusedSymbolicHeadOperations.reflexive;[exact ready|apply reflexive|exact x0]].
 - eapply (ArithmeticFusedSymbolicHeadStore.restrict _ _ s);[apply under;exact ready|apply under;exact r1|apply under;exact s1|apply reflexive| |apply here].
   destruct x0 as [W [T [mt st]]];exists W,T;split;apply under;assumption. }
 eapply ArithmeticGuardedDevelopedNormals.grades;[eapply and_left;exact ready|eapply and_left;eapply and_right;exact ready|exact x0|exact d|
 exact(ArithmeticGreedyProductGrades.move_read _ _ _ _ _ _ _ _ _ _ _ J f m a)|exact(ArithmeticGreedyProductGrades.move_read _ _ _ _ _ _ _ _ _ _ _ J f m b)].
Qed.
Theorem components G C R V H n D A B U T a b u v
 PA PU PB PT p q r s sa su sb sv da du db dv k j l h L J K X
 (raw:derives G(model0 C R(Succ C)))(graph:derives G(ArithmeticSuperdevelopment.model V R(Succ C)H))
 (sA:sc G n A)(sB:sc G(Succ n)B)(ea:derives G(opt V H n A U))(eb:derives G(opt V H(Succ n)B T))
 (ad:read0 G PA p n D A a sa da k L)(ud:read0 G PU q n D U u su du j J)
 (bd:read0 G PB r (Succ n)(extend D a)B b sb db l K)(vd:read0 G PT s (Succ n)(extend D u)T v sv dv h X):
 derives G(And(Eq a u)(And(Eq b v)(And(Eq da du)(Eq db dv)))).
Proof.
 pose (z:=optional G PA PU p q C R V H n D A U a u sa su da du k j L J raw graph sA ea ad ud).
 pose (eqA:=and_left _ _ _ z);pose (vd1:=ArithmeticGreedyBetaInterfaces.recontext G PT s (Succ n)(extend D u)(extend D a) T v sv dv h X
 (ArithmeticBinaryConstructors.binary_equal G GExtend D u D a (eq_reflexivity G D)(symmetry _ _ _ eqA)) vd).
 pose (w:=optional G PB PT r s C R V H (Succ n)(extend D a)B T b v sb sv db dv l h K X raw graph sB eb bd vd1).
 apply and_intro;[exact eqA|apply and_intro;[eapply and_left;exact w|apply and_intro;[eapply and_right;exact z|eapply and_right;exact w]]].
Qed.
End ArithmeticGuardedDevelopedGrades.
Print Assumptions ArithmeticGuardedDevelopedGrades.components.
