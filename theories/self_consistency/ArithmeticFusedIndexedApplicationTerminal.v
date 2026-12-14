(** A reached application uses five original formation/typing observations
    on the same residual window and the computed dependent classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedResidualObservation ArithmeticFusedFutureModalWorld ArithmeticFusedFutureModalProducts
 ArithmeticFusedTerminalApplication ArithmeticFusedTerminalApplicationRead ArithmeticFusedIndexedApplicationRead ArithmeticFusedPathAnnotation.
Module ArithmeticFusedIndexedApplicationTerminal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module O:=ArithmeticFusedResidualObservation.ArithmeticFusedResidualObservation.
Module A:=ArithmeticFusedTerminalApplication.ArithmeticFusedTerminalApplication.
Module AR:=ArithmeticFusedTerminalApplicationRead.ArithmeticFusedTerminalApplicationRead.
Module M:=ArithmeticFusedFutureModalProducts.ArithmeticFusedFutureModalProducts.
Module I:=ArithmeticFusedIndexedApplicationRead.ArithmeticFusedIndexedApplicationRead.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation sc q op xs:=(fact (Q.scope_table q) (Succ (Q.scope_bound q)) op xs).
Local Abbreviation nf:=ArithmeticFusedPathAnnotation.normal.
Local Abbreviation nat0 q a i:=(fact (Q.src_original q) (Succ (Q.src_bound q)) Natural [a;i]).
Local Abbreviation read q n t c:=(fact (Q.src_aux q) (Succ (Q.src_bound q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;c;t]).
Local Ltac field z:=first [exact z|exact (and_left _ _ _ z)|let t:=constr:(and_right _ _ _ z) in field t].
Definition observed p l n D f u A B C a b:=
 And (O.terminal p l n D f (pi A B)) (And (O.terminal p l n D u A)
 (And (O.terminal p l n D A (sort a)) (And (O.terminal p l (Succ n) (ext D A) B (sort b))
 (O.terminal p l n D C (sort b))))).
Definition data p n D u A B C a i b j c z:=let q:=W.core p in
 And (Le n (W.price p)) (And (Le A (W.price p)) (And (sc q Context [n;D]) (And (sc q Context [Succ n;ext D A])
 (And (nf q n A) (And (nf q n C) (And (read q n A c) (And (read q n u z) (And (nat0 q a i)
 (And (Le (sort a) (Q.src_bound q)) (And (nat0 q b j) (And (Le (sort b) (Q.src_bound q))
 (And (sc q Scope [n;pi A B]) (sc q Scope [Succ n;B]))))))))))))).
Lemma observed_ren p l n D f u A B C a b h:rename_formula h (observed p l n D f u A B C a b)=
 observed (W.ren h p) (rn h l) (rn h n) (rn h D) (rn h f) (rn h u) (rn h A) (rn h B) (rn h C) (rn h a) (rn h b).
Proof. unfold observed;cbn [rename_formula];rewrite !O.terminal_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma data_ren p n D u A B C a i b j c z h:rename_formula h (data p n D u A B C a i b j c z)=
 data (W.ren h p) (rn h n) (rn h D) (rn h u) (rn h A) (rn h B) (rn h C) (rn h a) (rn h i) (rn h b) (rn h j) (rn h c) (rn h z).
Proof. unfold data,nf;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition at_extent G p l n D f u A B C a i b j c z e (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (row:derives G (observed p l n D f u A B C a b)) (args:derives G (data p n D u A B C a i b j c z))
 (value:derives G (I.computed (W.core p) n u B C)) (paid:derives G (Le (Add l e) (W.reach p))):
 derives G (W.all (O.window p e) n D (app f u) C).
Proof.
 pose (new:=O.window p e).
 assert (select0:forall n D t T,derives G (O.terminal p l n D t T)->derives G (W.all new n D t T))
 by (intros;apply O.select with (a:=l);assumption).
 eapply (AR.from_result G new n D f u A B C a i b j c z);[|exact value].
 apply and_intro;[exact m|apply and_intro;[apply select0;field row|apply and_intro;[apply select0;field row|]]].
 unfold A.fields,M.domain,M.codomain. unfold new,O.window in *.
 destruct p as [q root reach price];repeat first [solve [field args]|solve [apply select0;field row]|apply and_intro].
Defined.
Definition close G p l n D f u A B C a i b j c z (m:derives G (ArithmeticTypingOffsetSetup.conditions (W.core p)))
 (row:derives G (observed p l n D f u A B C a b)) (args:derives G (data p n D u A B C a i b j c z))
 (value:derives G (I.computed (W.core p) n u B C)):derives G (O.terminal p l n D (app f u) C).
Proof.
 pose (k:=W.reach p).
 pose proof (ArithmeticBoundedQuantifierBlocks.push 1 k G _ m) as mm;unfold ArithmeticQuantifierBlocks.raise in mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 1 k G _ row) as rr;unfold ArithmeticQuantifierBlocks.raise in rr;rewrite observed_ren in rr.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 1 k G _ args) as aa;unfold ArithmeticQuantifierBlocks.raise in aa;rewrite data_ren in aa.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 1 k G _ value) as dd;unfold ArithmeticQuantifierBlocks.raise in dd;rewrite I.computed_ren in dd.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;unfold O.allowance,up;rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply (at_extent _ (W.up0 1 p) (up 1 l) (up 1 n) (up 1 D) (up 1 f) (up 1 u) (up 1 A) (up 1 B)
   (up 1 C) (up 1 a) (up 1 i) (up 1 b) (up 1 j) (up 1 c) (up 1 z) (Var 0));first [apply under;assumption|apply here].
Defined.
End ArithmeticFusedIndexedApplicationTerminal.
Print Assumptions ArithmeticFusedIndexedApplicationTerminal.close.
