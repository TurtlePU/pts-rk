(** Use the actual retained child frame to type the computed product and
    lambda at all guarded worlds.  The child's future range is unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureBinderReturn ArithmeticFusedFutureComputedEntry ArithmeticFusedFutureGuardedResult
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedQuotation
 ArithmeticFusedFutureGuardedBinder ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureModalWorld
 ArithmeticFusedFutureModalProducts ArithmeticFusedFutureModalAbstractions ArithmeticFusedEnvironmentWidth
 ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation.
Module ArithmeticFusedFutureGuardedAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation worlds:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation modal:=ArithmeticFusedFutureGuardedBinder.parameters.
Local Abbreviation strong s v:=(ArithmeticFusedFutureGuardedResult.point (local s v) (worlds s v)).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation srcb:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation sort g:=(unary TSort g).
Local Abbreviation grade s g i:=(fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Natural [g;i]).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in field R].
Lemma original_ren s op xs f:rename_formula f (fact (ArithmeticTypingOffsetParameters.src_original (target s))
 (Succ (srcb (target s))) op xs)=fact (ArithmeticTypingOffsetParameters.src_original (target (move_setup f s)))
 (Succ (srcb (target (move_setup f s)))) op (map (rename_term f) xs).
Proof. rewrite fact_rename,<-target_ren;reflexivity. Qed.
Lemma normal_ren s op xs f:rename_formula f (fact (ArithmeticTypingOffsetParameters.src_aux (target s))
 (Succ (srcb (target s))) op xs)=fact (ArithmeticTypingOffsetParameters.src_aux (target (move_setup f s)))
 (Succ (srcb (target (move_setup f s)))) op (map (rename_term f) xs).
Proof. rewrite fact_rename,<-target_ren;reflexivity. Qed.
Definition sort_bound G s v t g u V (h:derives G (start s v)) (r:derives G (strong s v t (sort g) u V)):
 derives G (Le (sort g) (srcb (target s))).
Proof.
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _
  (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [Succ Zero;depth v;env v;sort g;V] 3
  ltac:(field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ r))))))|
 apply ArithmeticFusedFutureGuardedBinder.worker_room].
Defined.
Section Binder.
Variables (G:list formula) (s:setup) (v:frame) (A Y H0 I:term) (a:nat->term).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v a.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) I.
Variables (parent:derives G (start s v)) (next:derives G (start child after)).
Lemma same_worlds:worlds child after=worlds s v. Proof. reflexivity. Qed.
Definition declaration g gi V
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)))
 (r:derives G (strong s v A (sort g) Y V)) (num:derives G (grade s g gi))
 (by0:derives G (Le Y (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (bs:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (ArithmeticFusedEnvironmentWidth.limit (bound s))) (price s)))
 (br:derives G (Le (ArithmeticFusedDomainQuotation.capacity (ArithmeticFusedEnvironmentWidth.limit (bound s))) (price s))):
 derives G (ArithmeticFusedFutureGuardedBinder.declaration_result s v Y g gi).
Proof.
 eapply ArithmeticFusedFutureGuardedBinder.construct;
 [exact parent|exact en|exact r|exact num|exact (ArithmeticFusedFutureGuardedLeaves.context_scope _ _ _ next)|exact by0|exact bs|exact br].
Defined.
Definition codomain b bg bi Z V (r:derives G (strong child after b (sort bg) Z V)) (num:derives G (grade s bg bi)):
 derives G (ArithmeticFusedFutureModalProducts.codomain (modal s v) (depth v) (context v) Y Z bg bi).
Proof.
 unfold ArithmeticFusedFutureModalProducts.codomain;apply and_intro;
 [exact (ArithmeticFusedFutureGuardedLeaves.source_numeral _ _ _ _ _ parent num)|].
 apply and_intro;[exact (sort_bound _ _ _ _ _ _ _ next r)|].
 exact (ArithmeticFusedFutureGuardedBinder.sorted _ _ _ _ _ _ _ next r).
Defined.
Definition product_at b Z V g gi bg bi gg ggi q
 (da:derives G (ArithmeticFusedFutureGuardedBinder.declaration s v Y g gi q))
 (r:derives G (strong child after b (sort bg) Z V)) (ng:derives G (grade s bg bi))
 (nt:derives G (grade s gg ggi))
 (mx:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Maximum [Succ gi;bi;ggi])):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) (binary TPi Y Z) (sort gg)).
Proof.
 eapply (ArithmeticFusedFutureModalProducts.product _ (modal s v));
 [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ parent))))|].
 unfold ArithmeticFusedFutureModalProducts.data;apply and_intro;[exact da|].
 apply and_intro;[exact (codomain _ _ _ _ _ r ng)|apply and_intro];
 eapply ArithmeticFusedFutureGuardedLeaves.source_fact;[exact parent|exact nt|exact parent|exact mx].
Defined.
Definition abstraction_at b t Z U V Vt g gi bg bi q
 (da:derives G (ArithmeticFusedFutureGuardedBinder.declaration s v Y g gi q))
 (r:derives G (strong child after b (sort bg) Z V)) (rt:derives G (strong child after t b U Vt))
 (ng:derives G (grade s bg bi))
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K child) (depth after) (env after))):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v)
  (binary TLam Y U) (binary TPi Y Z)).
Proof.
 eapply (ArithmeticFusedFutureModalAbstractions.abstraction _ (modal s v));
 [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ parent))))|].
 unfold ArithmeticFusedFutureModalAbstractions.data;apply and_intro;[exact da|].
 apply and_intro;[exact (codomain _ _ _ _ _ r ng)|apply and_intro].
 - exact (ArithmeticFusedFutureGuardedQuotation.low_normal _ _ _ _ _ _ _ next en (and_left _ _ _ r)).
 - exact (ArithmeticFusedFutureGuardedBinder.aligned _ _ _ _ _ _ _ _ _ _ next rt r).
Defined.
End Binder.
Definition product_from_declaration G s v Y Z g gi bg bi gg ggi
 (parent:derives G (start s v))
 (da:derives G (ArithmeticFusedFutureGuardedBinder.declaration_result s v Y g gi))
 (db:derives G (ArithmeticFusedFutureModalProducts.codomain (modal s v) (depth v) (context v) Y Z bg bi))
 (nt:derives G (grade s gg ggi))
 (mx:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Maximum [Succ gi;bi;ggi])):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) (binary TPi Y Z) (sort gg)).
Proof.
 eapply ArithmeticFusedFutureGuardedBinder.open_declaration;[exact da|].
 intros J f move q decl.
 pose proof (move _ parent) as pp;rewrite start_ren in pp.
 pose proof (move _ db) as cod;
 rewrite ArithmeticFusedFutureModalProducts.codomain_ren,ArithmeticFusedFutureGuardedBinder.parameters_ren in cod.
 pose proof (move _ (ArithmeticFusedFutureGuardedLeaves.source_fact _ _ _ _ _ parent nt)) as num;
 rewrite original_ren in num.
 pose proof (move _ (ArithmeticFusedFutureGuardedLeaves.source_fact _ _ _ _ _ parent mx)) as maximum;
 rewrite original_ren in maximum.
 rewrite ArithmeticFusedFutureGuardedWorld.all_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (ArithmeticFusedFutureModalProducts.product _ (modal (move_setup f s) (move_frame f v)));
 [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ pp))))|].
 unfold ArithmeticFusedFutureModalProducts.data;apply and_intro;[exact decl|].
 apply and_intro;[exact cod|apply and_intro;[exact num|exact maximum]].
Defined.
Definition abstraction_from_declaration G s v Y Z U g gi bg bi
 (parent:derives G (start s v))
 (da:derives G (ArithmeticFusedFutureGuardedBinder.declaration_result s v Y g gi))
 (db:derives G (ArithmeticFusedFutureModalProducts.codomain (modal s v) (depth v) (context v) Y Z bg bi))
 (nb:derives G (fact (ArithmeticTypingOffsetParameters.src_aux (target s)) (Succ (srcb (target s)))
  (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Succ (depth v);Z]))
 (body:derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (Succ (depth v)) (binary GExtend (context v) Y) U Z)):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) (binary TLam Y U) (binary TPi Y Z)).
Proof.
 eapply ArithmeticFusedFutureGuardedBinder.open_declaration;[exact da|].
 intros J f move q decl.
 pose proof (move _ parent) as pp;rewrite start_ren in pp.
 pose proof (move _ db) as cod;
 rewrite ArithmeticFusedFutureModalProducts.codomain_ren,ArithmeticFusedFutureGuardedBinder.parameters_ren in cod.
 pose proof (move _ nb) as nf;rewrite normal_ren in nf.
 pose proof (move _ body) as tt;rewrite ArithmeticFusedFutureGuardedWorld.all_ren,
 ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticBinaryConstructors.binary_rename in tt.
 rewrite ArithmeticFusedFutureGuardedWorld.all_ren,ArithmeticFusedFutureGuardedFrame.worlds_ren,
 !ArithmeticBinaryConstructors.binary_rename.
 eapply (ArithmeticFusedFutureModalAbstractions.abstraction _ (modal (move_setup f s) (move_frame f v)));
 [field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ pp))))|].
 unfold ArithmeticFusedFutureModalAbstractions.data;apply and_intro;[exact decl|].
 apply and_intro;[exact cod|apply and_intro;[exact nf|exact tt]].
Defined.
Section Constructed.
Variables (G:list formula) (s:setup) (v:frame) (A Y H0 I:term) (a:nat->term).
Let child:=ArithmeticFusedFutureBinderReturn.setup s v a.
Let after:=ArithmeticFusedFutureBinderReturn.frame s v A Y H0 (remaining v) I.
Variables (parent:derives G (start s v)) (next:derives G (start child after))
 (en:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) (env v)))
 (by0:derives G (Le Y (ArithmeticFusedEnvironmentWidth.limit (bound s))))
 (bs:derives G (Le (ArithmeticPolynomialWorkerScope.capacity (ArithmeticFusedEnvironmentWidth.limit (bound s))) (price s)))
 (br:derives G (Le (ArithmeticFusedDomainQuotation.capacity (ArithmeticFusedEnvironmentWidth.limit (bound s))) (price s))).
Definition product b Z V V0 g gi bg bi gg ggi
 (ra:derives G (strong s v A (sort g) Y V0)) (na:derives G (grade s g gi))
 (r:derives G (strong child after b (sort bg) Z V)) (ng:derives G (grade s bg bi))
 (nt:derives G (grade s gg ggi))
 (mx:derives G (fact (syntax_table (classifier s)) (Succ (syntax_bound (classifier s))) Maximum [Succ gi;bi;ggi])):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) (binary TPi Y Z) (sort gg)).
Proof.
 eapply product_from_declaration;
 [exact parent|exact (declaration _ _ _ _ _ _ _ _ parent next _ _ _ en ra na by0 bs br)|
 exact (codomain _ _ _ _ _ _ _ _ parent next _ _ _ _ _ r ng)|exact nt|exact mx].
Defined.
Definition abstraction b t Z U V Vt V0 g gi bg bi
 (ra:derives G (strong s v A (sort g) Y V0)) (na:derives G (grade s g gi))
 (r:derives G (strong child after b (sort bg) Z V)) (rt:derives G (strong child after t b U Vt))
 (ng:derives G (grade s bg bi))
 (ne:derives G (ArithmeticHereditaryNormalSyntax.environment (K child) (depth after) (env after))):
 derives G (ArithmeticFusedFutureGuardedWorld.all (worlds s v) (depth v) (context v) (binary TLam Y U) (binary TPi Y Z)).
Proof.
 eapply abstraction_from_declaration;
 [exact parent|exact (declaration _ _ _ _ _ _ _ _ parent next _ _ _ en ra na by0 bs br)|
 exact (codomain _ _ _ _ _ _ _ _ parent next _ _ _ _ _ r ng)|
 exact (ArithmeticFusedFutureGuardedQuotation.low_normal _ _ _ _ _ _ _ next ne (and_left _ _ _ r))|
 exact (ArithmeticFusedFutureGuardedBinder.aligned _ _ _ _ _ _ _ _ _ _ next rt r)].
Defined.
End Constructed.
End ArithmeticFusedFutureGuardedAssembly.
Print Assumptions ArithmeticFusedFutureGuardedAssembly.declaration.
Print Assumptions ArithmeticFusedFutureGuardedAssembly.product_at.
Print Assumptions ArithmeticFusedFutureGuardedAssembly.abstraction_at.
Print Assumptions ArithmeticFusedFutureGuardedAssembly.product.
Print Assumptions ArithmeticFusedFutureGuardedAssembly.abstraction.
