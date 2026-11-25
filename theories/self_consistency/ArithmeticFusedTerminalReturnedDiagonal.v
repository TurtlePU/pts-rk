(** Identify both values of the recorded return, including the dependent
    classifier hidden in the original normalized application derivation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations
 ArithmeticHereditaryFunctionLeaves ArithmeticFusedBinderAssembly ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticTypingFunctionality ArithmeticReadbackFunctionality ArithmeticSubstitutionFunctionality ArithmeticNormalizedApplicationOrigin
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyContext
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedFutureGuardedCompletion ArithmeticFusedFutureWindow ArithmeticWorkerConstructionSetup
 ArithmeticFusedTerminalProductSorts ArithmeticFusedTerminalNormalArgument ArithmeticFusedTerminalOperands
 ArithmeticFusedTerminalDiagonal ArithmeticFusedCapturedSlots ArithmeticFusedCapturedMemory.
Module ArithmeticFusedTerminalReturnedDiagonal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Local Abbreviation s0:=(unary TSort (nc 0)). Local Abbreviation v0:=(unary TVar (nc 0)).
Local Abbreviation prod0:=(binary TPi s0 v0). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=rename_parameters.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation low_sub J u:=(fact (syntax_table J) (Succ (syntax_bound J)) Substitute [Zero;u;v0;u]).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation nm J a i:=(fact (syntax_table J) (Succ (syntax_bound J)) Natural [a;i]).
Local Abbreviation world:=ArithmeticFusedFutureGuardedFrame.worlds.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition classifier G J n D f u V A B a av b bv raw dc du (m:derives G (conditions J))
 (ft:derives G (typing J n D f prod0)) (sub:derives G (low_sub J u))
 (p:derives G (ArithmeticNormalizedApplicationOrigin.parts J n D f u V A B a av b bv raw dc du)):
 derives G (Eq V u).
Proof.
 pose proof (original_model _ _ m) as mo;pose proof (normal_model _ _ m) as ma.
 assert (e:derives G (Eq (binary TPi A B) prod0)) by
 (eapply ArithmeticTypingFunctionality.type_unique;[exact mo|exact ma|field p|exact ft]).
 pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ e) as eb.
 assert (st:derives G (fact (syntax_table J) (Succ (syntax_bound J)) Substitute [Zero;u;v0;raw])).
 { eapply ArithmeticFactTransport.transport;[|exact (ltac:(field p):derives G (fact (syntax_table J) (Succ (syntax_bound J)) Substitute [Zero;u;B;raw]))].
 repeat first [split|exact eb|apply eq_reflexivity|exact tt]. }
 pose proof (ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ mo st sub) as er.
 assert (rr:derives G (read J n u dc V)).
 { eapply ArithmeticFactTransport.transport;[|exact (ltac:(field p):derives G (read J n raw dc V))].
 repeat first [split|exact er|apply eq_reflexivity|exact tt]. }
 eapply (ArithmeticReadbackFunctionality.readback_unique _ true);[exact mo|exact ma|exact rr|field p].
Defined.
Definition shape G J n E a b i j f u y (m:derives G (conditions J)) (na:derives G (nm J a i)) (nb:derives G (nm J b j))
 (gf:derives G (get J E i f)) (gu:derives G (get J E j u))
 (row:derives G (replaced J Zero n E (app (var a) (var b)) y)):derives G (Eq y (app f u)).
Proof.
 eapply ArithmeticFusedTerminalOperands.images;[exact m|exact row|].
 intros H g F U mv e rf ru;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ m) as mm;rewrite conditions_rename in mm.
 pose proof (mv _ gf) as hf;rewrite get_rename in hf. pose proof (mv _ gu) as hu;rewrite get_rename in hu.
 pose proof (mv _ na) as hna;rewrite ArithmeticCheckerFacts.fact_rename in hna. pose proof (mv _ nb) as hnb;rewrite ArithmeticCheckerFacts.fact_rename in hnb.
 rewrite ArithmeticArgumentPruning.unary_rename in rf,ru.
 pose proof (ArithmeticFusedBinderAssembly.functional _ _ mm) as func.
 eapply transitivity;[exact e|apply ArithmeticBinaryConstructors.binary_equal;apply symmetry].
 - exact (ArithmeticHereditaryFunctionLeaves.variable_value _ (ArithmeticFusedBinderAssembly.worker (ren g J)) _ _ _ _ _ _ _ func hna hf rf).
 - exact (ArithmeticHereditaryFunctionLeaves.variable_value _ (ArithmeticFusedBinderAssembly.worker (ren g J)) _ _ _ _ _ _ _ func hnb hu ru).
Defined.
Definition returned G s v w Z (r:R.ready G s v w Z) (active:derives G (Le (Succ Zero) (duration s)))
 O P Q m q clock k C E A b rank y V seed grade af au i j f u
 (slots:derives G (ArithmeticFusedCapturedSlots.slots (K s) (interpretation s) (world s v) seed grade (depth v) (context v) E))
 (env_nf:derives G (ArithmeticHereditaryNormalSyntax.environment (K s) (depth v) E))
 (na:derives G (nm (K s) af i)) (nb:derives G (nm (K s) au j))
 (gf:derives G (get (K s) E i f)) (gu:derives G (get (K s) E j u))
 (tf:derives G (typing (interpretation s) (depth v) (context v) f prod0))
 (tu:derives G (typing (interpretation s) (depth v) (context v) u s0))
 (answer:derives G (ArithmeticFusedCapturedMemory.answer_point O (K s) (interpretation s) P Q m q clock k C
   (depth v) (context v) E (app (var af) (var au)) A b rank y V)):
 derives G (And (Eq y (app f u)) (And (Eq V u) (W.all (world s v) (depth v) (context v) y V))).
Proof.
 pose proof (ArithmeticFusedTerminalDiagonal.compact_model G s v w Z r) as mk.
 pose proof (R.facts r R.Started) as st.
 pose proof (ArithmeticFusedFutureGuardedCompletion.target_model _ _ _ st) as mj.
 pose proof (ArithmeticFusedFutureWindow.prefix _ _ _ st) as model.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ answer))) as out.
 assert (ey:derives G (Eq y (app f u))) by (eapply shape;[exact mk|exact na|exact nb|exact gf|exact gu|field out]).
 pose proof (ArithmeticHereditaryNormalOperations.lookup_normal _ _ _ _ _ _ mk env_nf gu) as nf.
 pose proof (ArithmeticFusedTerminalNormalArgument.substitution _ s (depth v) u mk model nf
   (ArithmeticFusedTerminalProductSorts.zero_grade _ _ _ _ _ r active)) as sub.
 pose proof (ArithmeticTypingOffsetModels.old_fact _ _ _ _ model sub) as subH.
 assert (ev:derives G (Eq V u)).
 { eapply (ArithmeticFusedTerminalOperands.high G (interpretation s) (depth v) (context v) f u y V);[exact mj|field out|field out|exact ey|].
   intros H h A1 B1 ca av cb bv raw dc du mv parts;cbn [rename_formula].
   eapply classifier;[| | |exact parts].
   - pose proof (mv _ mj) as x;rewrite conditions_rename in x;exact x.
   - pose proof (mv _ tf) as x;rewrite typing_rename in x;exact x.
   - pose proof (mv _ subH) as x;rewrite ArithmeticCheckerFacts.fact_rename in x;exact x. }
 apply and_intro;[exact ey|apply and_intro;[exact ev|]].
 eapply ArithmeticFusedFutureGuardedLeaves.values;[apply symmetry;exact ey|apply symmetry;exact ev|].
 exact (ArithmeticFusedTerminalDiagonal.stored _ _ _ _ _ r active _ _ _ _ _ _ _ _ slots env_nf gf gu tf tu).
Defined.
End ArithmeticFusedTerminalReturnedDiagonal.
Print Assumptions ArithmeticFusedTerminalReturnedDiagonal.returned.
