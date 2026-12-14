(** Recover an actual hereditary single substitution from the ordinary
    substitution graph and normality of its determined value. Its finite
    worker allowance depends only on the data and the identity extension. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticAdditionOrder ArithmeticCallSyntax ArithmeticCallBounds ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticSubstitutionFunctionality ArithmeticRawSingleSubstitution ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticFusedRawEndpoint ArithmeticFusedReturnedReset ArithmeticFusedZeroReentry ArithmeticFusedZeroReplaySyntax ArithmeticFusedZeroFrameWitnesses
 ArithmeticWorkerBodyZeroOutputs ArithmeticRawReplacementProgram ArithmeticUniformRawReplacement.
Module ArithmeticFusedReverseSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rawdata N:=(ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N)).
Local Abbreviation orig N t u y:=(ArithmeticCheckerFacts.fact (syntax_table N)(Succ(syntax_bound N)) Substitute [Zero;u;t;y]).
Local Abbreviation worker N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) op xs).
Local Abbreviation output N n t u y:=(worker N SubstituteForm [Zero;Zero;n;t;u;y]).
Local Abbreviation query:=ArithmeticHereditaryProgram.query.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation rn:=rename_term.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition determined N t u y:=BAll (syntax_bound N) (Imp (ArithmeticCheckerFacts.fact (shift_term (syntax_table N))(Succ (shift_term (syntax_bound N))) Substitute [Zero;shift_term u;shift_term t;Var 0]) (Eq (Var 0)(shift_term y))).
Lemma determined_ren N t u y f:rename_formula f (determined N t u y)=determined (rename_parameters f N)(rn f t)(rn f u)(rn f y).
Proof. unfold determined,BAll;cbn [rename_formula rename_term];rewrite ArithmeticCheckerFacts.fact_rename;cbn [map rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition use G N t u y x (F:derives G (determined N t u y)) (O:derives G (orig N t u x)):derives G (Eq x y).
Proof. pose proof (all_elim _ _ x F) as e;unfold inst in e;cbn [subst_formula subst_term replace_zero] in e;rewrite ArithmeticCheckerFacts.fact_subst in e;cbn [map subst_term replace_zero] in e;rewrite !instantiate_shift_term in e.
 eapply imp_elim;[eapply imp_elim;[exact e|apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Substitute [Zero;u;t;x] 3 O)]|exact O].
Qed.
Definition literal G N t u y (M:derives G (conditions N)) (O:derives G (orig N t u y)):derives G (determined N t u y).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as m;rewrite conditions_rename in m.
 pose proof (renaming _ _ Datatypes.S O) as o;rewrite ArithmeticCheckerFacts.fact_rename in o.
 apply all_intro,imp_intro,imp_intro;eapply ArithmeticSubstitutionFunctionality.substitution_unique;
 [apply under,under;exact (original_model _ _ m)|apply here|apply under,under;exact o].
Qed.
Definition input N m d n I t u y:=And (ArithmeticFusedRawEndpoint.data N N m n (Succ n)(ext I u) t y)
 (And (rawdata N d n t u) (And (worker N Push [Zero;n;u;ext I u]) (Le (query SubstituteForm [Zero;Zero;n;t;u;y]) (worker_bound N)))).
Lemma input_ren N m d n I t u y f:rename_formula f (input N m d n I t u y)=input (rename_parameters f N)(rn f m)(rn f d)(rn f n)(rn f I)(rn f t)(rn f u)(rn f y).
Proof. unfold input,query;cbn [rename_formula];rewrite ArithmeticFusedRawEndpoint.data_ren,ArithmeticWorkerBodyZeroOutputs.data_rename,ArithmeticHereditaryFacts.fact_rename,
 ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition base N m d n I t u y:=And (ArithmeticFusedRawEndpoint.data N N m n (Succ n)(ext I u) t y)
 (And (rawdata N d n t u) (worker N Push [Zero;n;u;ext I u])).
Lemma base_ren N m d n I t u y f:rename_formula f (base N m d n I t u y)=base (rename_parameters f N)(rn f m)(rn f d)(rn f n)(rn f I)(rn f t)(rn f u)(rn f y).
Proof. unfold base;cbn [rename_formula];rewrite ArithmeticFusedRawEndpoint.data_ren,ArithmeticWorkerBodyZeroOutputs.data_rename,ArithmeticHereditaryFacts.fact_rename;
 cbn [map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition ordinary G N T d n I t u y (M:derives G (conditions N)) (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) T))
 (D:derives G (rawdata N d n t u)) (PU:derives G (worker N Push [Zero;n;u;ext I u]))
 (R:derives G (ArithmeticFusedZeroReplaySyntax.raw (worker_bound N) T n (ext I u) t y)):derives G (orig N t u y).
Proof.
 eapply (ArithmeticRawSingleSubstitution.single _ _ _ _ _ _ d n I u t y);
 [exact (original_model _ _ M)|exact MT|exact (worker_model _ _ M)|exact (ArithmeticFusedReturnedReset.identity _ _ _ _ _ M PU)|get D|get D|get D|exact R|get D|get D|get D].
Qed.
Definition recognizes G N T m d n I t u y (F:derives G (base N m d n I t u y)) (MT:derives G (ArithmeticFusedZeroReplaySyntax.raw_model N (worker_bound N) T))
 (O:derives G (determined N t u y)):derives G (ArithmeticFusedRawEndpoint.recognizes N T n (ext I u) t y).
Proof.
 pose proof (renaming _ _ Datatypes.S F) as f;rewrite base_ren in f.
 pose proof (renaming _ _ Datatypes.S O) as o;rewrite determined_ren in o.
 pose proof (renaming _ _ Datatypes.S MT) as mt;unfold ArithmeticFusedZeroReplaySyntax.raw_model in mt;rewrite ArithmeticRawReplacementProgram.model_rename in mt.
 apply all_intro,imp_intro,imp_intro;eapply use;[apply under,under;exact o|].
 pose proof (and_left _ _ _ f) as df.
 eapply (ordinary _ (rename_parameters Datatypes.S N)(shift_term T)(shift_term d)(shift_term n)(shift_term I));[apply under,under;get df|apply under,under;exact mt|apply under,under;get f|apply under,under;get f|].
 unfold shift_term;rewrite <-ArithmeticBinaryConstructors.binary_rename;apply here.
Qed.
Theorem replay G N m d n I t u y (F:derives G (base N m d n I t u y)) (O:derives G (determined N t u y)):
 derives G (ArithmeticFusedRawEndpoint.result N m n (ext I u) t y).
Proof.
 apply (ArithmeticFusedRawEndpoint.model G N (worker_bound N));intros K g mv T MT.
 rewrite ArithmeticFusedRawEndpoint.result_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof (mv _ F) as f;rewrite base_ren in f. pose proof (mv _ O) as o;rewrite determined_ren in o.
 exact (ArithmeticFusedRawEndpoint.realize K (rename_parameters g N)(rename_parameters g N)(rn g m)(rn g n)(Succ(rn g n))(ext (rn g I)(rn g u))(rn g t)(rn g y) T
 (and_left _ _ _ f) MT (recognizes _ _ _ _ _ _ _ _ _ _ f MT o)).
Qed.
Definition finish G N m d n I t u y (F:derives G (base N m d n I t u y)) (R:derives G (ArithmeticFusedRawEndpoint.result N m n (ext I u) t y))
 (B:derives G (Le (query SubstituteForm [Zero;Zero;n;t;u;y]) (worker_bound N))):derives G (output N n t u y).
Proof.
 pose proof (and_left _ _ _ F) as df.
 eapply ArithmeticHereditaryConstructors.substitute;[exact (worker_model _ _ ltac:(get df))|get F| |exact B].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ R))];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry,ArithmeticAdditionOrder.left_zero].
Qed.
Theorem run G N m d n I t u y (F:derives G (input N m d n I t u y)) (O:derives G (determined N t u y)):derives G (output N n t u y).
Proof.
 assert (B:derives G (base N m d n I t u y)) by (apply and_intro;[get F|apply and_intro;get F]).
 eapply finish;[exact B|exact (replay _ _ _ _ _ _ _ _ _ B O)|get F].
Qed.
End ArithmeticFusedReverseSubstitution.
Print Assumptions ArithmeticFusedReverseSubstitution.run.
