(** Reuse a bounded block's actual witnesses while deriving a new matrix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.
Module ArithmeticBoundedBlockMapping.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition witness_implication k : forall V G A,
 derives (context k V G) (Imp A (raise k (exists_block k V A))).
Proof.
 induction k;intros V G A.
 - rewrite raise_zero;apply imp_intro,here.
 - cbn [context exists_block].
   pose (B:=exists_block k (shift_term V) A).
   assert (D:derives (Le (Var 0) (shift_term V)::map shift_formula G)
    (Imp B (shift_formula (BEx V B)))).
   { apply imp_intro,fresh_exists,and_intro;[apply under,here|apply here]. }
   pose proof (push k (shift_term V) _ _ D) as K.
   unfold raise in K;cbn [rename_formula] in K.
   rewrite <-raise_next;apply imp_intro.
   eapply imp_elim;[apply under;exact K|].
   eapply imp_elim;[apply under;apply IHk|apply here].
Defined.
Definition map_block k V G A B
 (H:derives (A::context k V G) B)
 (HA:derives G (exists_block k V A)) : derives G (exists_block k V B).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HA].
 eapply imp_elim;[apply under;apply witness_implication|exact H].
Defined.
End ArithmeticBoundedBlockMapping.
Print Assumptions ArithmeticBoundedBlockMapping.map_block.
