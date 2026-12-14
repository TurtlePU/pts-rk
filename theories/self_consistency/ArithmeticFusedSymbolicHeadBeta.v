(** Residual of the genuine weak-head root beta against a developing
    lambda and argument. The two independently obtained contracta are
    compared inside a fixed supplied superdevelopment table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder
 ArithmeticSuperdevelopmentTriangleNode ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticGuardedSubstitutionSweep
 ArithmeticWorkerBodyParallelProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticWeakReadbackConstructors.
Module ArithmeticFusedSymbolicHeadBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation opt:=ArithmeticSuperdevelopmentBinder.observed.
Local Abbreviation super:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation square:=ArithmeticSuperdevelopmentSquareAt.law. Local Abbreviation fields:=ArithmeticSuperdevelopmentSubstitutionSquare.fields.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation weak V T n t c u:=(ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.WeakTarget [n;t;c;u]).
Local Abbreviation shape V T t:=(ArithmeticNormalizedFacts.fact T (Succ V) ArithmeticNormalizedProgram.NShape [t]).
Local Abbreviation cert:=(binary SContract). Local Abbreviation sc W T n u:=(fact T (Succ W) Scope [n;u]).
Definition observed_output G V H n t u v (eq:derives G (Eq u v))(edge:derives G (opt V H n t u)):derives G (opt V H n t v).
Proof.
 eapply or_elim;[exact edge|apply or_left;eapply transitivity;[apply here|apply under;exact eq]|apply or_right].
 eapply ArithmeticSuperdevelopmentTriangleNode.output;[apply under;exact eq|apply here].
Defined.
Definition body G V R m H n A b A' b' (M:derives G (super V R m H))(edge:derives G (pass V H n (lam A b)(lam A' b'))):
 derives G (opt V H (Succ n)b b').
Proof.
 eapply (ArithmeticSuperdevelopmentBinder.actual G true V R m H n A b (lam A' b') _ M edge).
 intros J f move C c shape0 _ e;rewrite binary_rename in shape0;rewrite ArithmeticSuperdevelopmentBinder.observed_rename.
 eapply (observed_output J _ _ _ _ c _);[apply symmetry;eapply binary_second;exact shape0|exact e].
Defined.
Theorem residual G W R H F L n A b C c x y u v (M:derives G (super W R (Succ W)H))(sq:derives G (square W H R (Succ W)F(Succ W)L))
 (sz:fields G L [v;u;y;x;c;b;n])(sb:derives G (sc W F (Succ n)b))(sx:derives G (sc W F n x))
 (op:derives G (pass W H n (lam A b)(lam C c)))(arg:derives G (pass W H n x y))(orig:derives G (raw W R b x u))(after:derives G (raw W R c y v)):
 derives G (pass W H n u v).
Proof.
 exact (ArithmeticGuardedSubstitutionSweep.square_at G W R H F L n b c x y u v sq sz sb sx (body _ _ _ _ _ _ _ _ _ _ M op) arg orig after).
Qed.
Theorem retained G W R H F L N T n A b C c x y u v d e (M:derives G (super W R (Succ W)H))(sq:derives G (square W H R (Succ W)F(Succ W)L))
 (sz:fields G L [v;u;y;x;c;b;n])(sb:derives G (sc W F (Succ n)b))(sx:derives G (sc W F n x))
 (op:derives G (pass W H n (lam A b)(lam C c)))(arg:derives G (pass W H n x y))(orig:derives G (raw W R b x u))(after:derives G (raw W R c y v))
 (normal:derives G (ArithmeticNormalizedFacts.model N R (Succ W)T(Succ N)))(sd:derives G (shape N T d))(se:derives G (shape N T e))
 (sC:derives G (sc W R n C))(sc0:derives G (sc W R (Succ n)c))(sy:derives G (sc W R n y))(sv:derives G (sc W R n v))
 (price:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;app(lam C c)y;cert d e;v])N)):
 derives G (And (weak N T n (app(lam C c)y)(cert d e)v)(pass W H n u v)).
Proof.
 apply and_intro;[exact (ArithmeticWeakReadbackConstructors.beta G N R (Succ W) T n C c y d e v normal sd se sC sc0 sy after sv price)|].
 exact (residual G W R H F L n A b C c x y u v M sq sz sb sx op arg orig after).
Qed.
End ArithmeticFusedSymbolicHeadBeta.
Print Assumptions ArithmeticFusedSymbolicHeadBeta.residual.
Print Assumptions ArithmeticFusedSymbolicHeadBeta.retained.
