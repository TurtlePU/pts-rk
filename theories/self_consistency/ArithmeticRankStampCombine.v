(** Join independently constructed children at a typed source constructor. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticNormalizedFacts
 ArithmeticRankStampPair ArithmeticRankStampNodes ArithmeticRankStampApplication ArithmeticRankStampWitness ArithmeticBinaryConstructors.
Module ArithmeticRankStampCombine.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticRankStampWitness.ArithmeticRankStampWitness.
Local Ltac carry m H rule:=let K:=fresh in pose proof (m _ H) as K;rewrite rule in K;
 repeat rewrite ArithmeticBinaryConstructors.binary_rename in K;exact K.
Definition binder G (lam:bool) P Z n D x y T g a i j (M:derives G (conditions P)) (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (binary (if lam then TLam else TPi) x y) T)) (BA:derives G (Le a (width P))) (BG:derives G (Le g (width P)))
 (L:derives G (output P Z n x i)) (R:derives G (output P Z (Succ n) y j))
 (BD:derives G (if lam then And (Le (Succ a) g) (Le j g) else Eq Zero Zero)):
 derives G (output P Z n (binary (if lam then TLam else TPi) x y) (if lam then g else Zero)).
Proof.
 eapply ArithmeticRankStampPair.pair;[exact L|exact R|]. intros K f m l h r d LL RR.
 rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 destruct lam;[eapply (ArithmeticRankStampNodes.binder _ true)|eapply (ArithmeticRankStampNodes.binder _ false)];
 first [carry m M conditions_rename|carry m Z0 graph_ren|carry m TY typing_rename|exact (m _ BA)|exact (m _ BG)|exact LL|exact RR|exact (m _ BD)].
Qed.
Definition application G P Z n D x y T g i j (Z0:derives G (graph P Z))
 (TY:derives G (typing P n D (binary TApp x y) T)) (BG:derives G (Le g (width P))) (AT:derives G (atomic P n x))
 (L:derives G (output P Z n x i)) (R:derives G (output P Z n y j)) (LT:derives G (Le (Succ j) i)) (LE:derives G (Le g i)):
 derives G (output P Z n (binary TApp x y) g).
Proof.
 eapply ArithmeticRankStampPair.pair;[exact L|exact R|]. intros K f m l h r d LL RR.
 rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply ArithmeticRankStampApplication.application;[carry m Z0 graph_ren|carry m TY typing_rename|exact (m _ BG)|
 unfold atomic in *;carry m AT ArithmeticNormalizedFacts.fact_rename|exact LL|exact RR|exact (m _ LT)|exact (m _ LE)].
Qed.
End ArithmeticRankStampCombine.
Print Assumptions ArithmeticRankStampCombine.binder.
Print Assumptions ArithmeticRankStampCombine.application.
