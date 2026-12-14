(** Construct a genuine diagonal lifted pass at a zero-cap ranked source.
    Every such node fits one uniform pass observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticNormalConstructors ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassRows ArithmeticWorkerBodyParallelProgram ArithmeticFactTransport ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticStationaryPassNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation query:=ArithmeticLiftedPassProgram.query.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation bind:=binder_stamp.
Local Abbreviation mark:=app_stamp.
Local Abbreviation app:=(binary TApp).
Local Abbreviation bt:=ArithmeticWorkerBodyParallelProgram.binder_tag.
Local Abbreviation rigid:=ArithmeticWorkerBodyParallelProgram.rigid.
Local Abbreviation grid:=ArithmeticLiftedPassRows.grid.
Local Abbreviation install:=ArithmeticLiftedPassConstructors.install.
Definition cap B:=query B B B B B.
Definition headroom G p q k s (S:derives G (Le (cap(p 0))(q 0)))(O:derives G (entry p (s 0)(s 1)(source k s)(stamp k s)(grade k s)(flag k))):derives G (Le (query (s 1)(source k s)(stamp k s)(source k s)(stamp k s)) (q 0)).
Proof. eapply transitive;[|exact S];unfold cap,query,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|exact (ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 1 O)|exact (ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 2 O)|exact (ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 3 O)]. Defined.
Definition room G B V (S:derives G (Le (cap B) V)):derives G (Le B V).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G Shift [B;B;B;B;B] 0)|exact S]. Defined.
Definition leaf G (q:fs) v n x l (M:derives G (tables q))(N:derives G (Le n(q 0)))(X:derives G (Le x(q 0)))(L:derives G (Le l(q 0)))
 (H:derives G (Le(query n (unary(ArithmeticNormalConstructors.leaf_tag v)x)l (unary(ArithmeticNormalConstructors.leaf_tag v)x) l)(q 0))):
 derives G (seen q n (unary(ArithmeticNormalConstructors.leaf_tag v)x)l (unary(ArithmeticNormalConstructors.leaf_tag v)x)l).
Proof. pose (s:=fun i=>nth i [n;x;Zero;l] Zero);eapply (install G q (ArithmeticLiftedPassProgram.Leaf v) s M);[intros [|[|[|[|i]]]] b;first [apply zero|exact N|exact X|exact L|destruct v;cbn in b;lia]|exact H|apply eq_reflexivity|apply eq_reflexivity]. Qed.
Definition binder G (q:fs) v n t u l r g c (M:derives G (tables q))(N:derives G (Le n(q 0)))(T:derives G (Le t(q 0)))(U:derives G (Le u(q 0)))(L:derives G (Le l(q 0)))(R:derives G (Le r(q 0)))(G0:derives G (Le g(q 0)))(C:derives G (Le c(q 0)))
 (H:derives G (Le (query n (binary(bt v)t u)(bind g c l r)(binary(bt v)t u)(bind g c l r))(q 0)))
 (A:derives G (seen q n t l t l))(B:derives G (seen q (Succ n) u r u r)):
 derives G (seen q n (binary(bt v)t u)(bind g c l r)(binary(bt v)t u)(bind g c l r)).
Proof. eapply (install G q (ArithmeticLiftedPassProgram.Binder v)(grid n t u l r g c t u l r Zero) M);[intros i _;eapply ArithmeticLiftedPassRows.grid_room;first [apply zero|assumption]|exact H|apply and_intro;assumption|apply eq_reflexivity]. Qed.
Definition keep G (q:fs) v n x z u l r g (M:derives G (tables q))(N:derives G (Le n(q 0)))(T:derives G (Le (rigid v x z)(q 0)))(U:derives G (Le u(q 0)))(L:derives G (Le l(q 0)))(R:derives G (Le r(q 0)))(G0:derives G (Le g(q 0)))(X:derives G (Le x(q 0)))(Z:derives G (Le z(q 0)))
 (H:derives G (Le (query n (app(rigid v x z)u)(mark g l r)(app(rigid v x z)u)(mark g l r))(q 0)))
 (A:derives G (seen q n (rigid v x z)l (rigid v x z)l))(B:derives G (seen q n u r u r)):
 derives G (seen q n (app(rigid v x z)u)(mark g l r)(app(rigid v x z)u)(mark g l r)).
Proof. eapply (install G q (ArithmeticLiftedPassProgram.Keep v)(grid n (rigid v x z) u l r g Zero x u l r z) M);[intros i _;eapply ArithmeticLiftedPassRows.grid_room;first [apply zero|assumption]|exact H|apply and_intro;assumption|apply eq_reflexivity]. Qed.
End ArithmeticStationaryPassNodes.
Print Assumptions ArithmeticStationaryPassNodes.keep.
