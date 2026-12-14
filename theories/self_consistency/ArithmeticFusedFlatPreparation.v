(** A fixed observer constructs the single-substitution replay from ordinary
    determination. Its identity, shifted scope, and Push are constructed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticVariableListBounds ArithmeticFusedFlatIdentity ArithmeticWorkerBodyZeroOutputs
 ArithmeticFusedRawEndpoint ArithmeticFusedReverseSubstitution ArithmeticFusedZeroSelection ArithmeticFusedZeroReentry ArithmeticStructuralCallBounds ArithmeticUniformRawReplacement.
Module ArithmeticFusedFlatPreparation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation lim:=ArithmeticVariableListBounds.limit.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rawdata N:=(ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N)).
Local Abbreviation worker N op xs:=(ArithmeticHereditaryFacts.fact (worker_table N)(Succ(worker_bound N)) op xs).
Local Abbreviation query:=ArithmeticHereditaryProgram.query.
Local Abbreviation rn:=rename_term.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Definition extension d:=ext (lim d) d.
Definition size d:=sum [Succ d;d;extension d].
Definition room N d:=And (Le (lim d)(syntax_bound N)) (And (Le (lim d)(worker_bound N))
 (And (ArithmeticFusedZeroReentry.reserve N (size d)) (And (Le (query EnvScope [d;Succ d;extension d])(worker_bound N))
 (And (Le (query Push [Zero;d;d;extension d])(worker_bound N)) (Le (query SubstituteForm [Zero;Zero;d;d;d;ArithmeticFusedZeroReentry.size (size d)])(worker_bound N)))))).
Lemma size_ren d g:rn g (size d)=size (rn g d).
Proof. unfold size,sum,extension;cbn [fold_right rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Lemma room_ren N d g:rename_formula g (room N d)=room (rename_parameters g N)(rn g d).
Proof. unfold room,query;cbn [rename_formula];rewrite !ArithmeticCallSyntax.invoke_rename,ArithmeticFusedZeroReentry.reserve_rename,size_ren,ArithmeticVariableListBounds.limit_rename;
 cbn [map rename_term];rewrite ArithmeticFusedZeroReentry.size_rename,size_ren;unfold extension;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticVariableListBounds.limit_rename;reflexivity. Qed.
Local Ltac mono:=unfold query,invoke,extension,binary,unary;repeat first [assumption|apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone|apply ArithmeticStructuralCallBounds.pair_monotone].
Definition prepare G N d n t u y I (M:derives G (conditions N)) (P:derives G (room N d)) (D:derives G (rawdata N d n t u))
 (Y:derives G (nf N n y)) (IB:derives G (Le I (lim d))) (ID:derives G (worker N Identity [n;I])) (IS:derives G (worker N EnvScope [n;n;I])):
 derives G (ArithmeticFusedReverseSubstitution.base N (size d) d n I t u y).
Proof.
 assert (bn:derives G (Le n d)) by (get D). assert (bu:derives G (Le u d)) by (get D). assert (bt:derives G (Le t d)) by (get D).
 assert (be:derives G (Le (ext I u) (extension d))) by mono.
 assert (dm:derives G (Le d (size d))) by (unfold size;ArithmeticFusedZeroSelection.pick).
 assert (sc:derives G (worker N EnvScope [n;Succ n;ext I u])).
 { eapply ArithmeticHereditaryConstructors.scope_extension;[exact (worker_model _ _ M)|exact IS|get D|];eapply transitive with (t:=query EnvScope [d;Succ d;extension d]);[mono|get P]. }
 assert (pu:derives G (worker N Push [Zero;n;u;ext I u])).
 { eapply ArithmeticHereditaryConstructors.push_zero;[exact (worker_model _ _ M)|exact ID|];eapply transitive with (t:=query Push [Zero;d;d;extension d]);[mono|get P]. }
 unfold ArithmeticFusedReverseSubstitution.base;apply and_intro.
 - unfold ArithmeticFusedRawEndpoint.data;apply and_intro;[exact M|apply and_intro;[exact M|apply and_intro]].
   + unfold ArithmeticUniformRawReplacement.inputs;apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (worker_model _ _ M)|apply and_intro;[exact sc|apply and_intro;[get D|]]]].
     apply and_intro;[eapply transitive;[exact bn|exact dm]|apply and_intro].
     * eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact bn|unfold size;ArithmeticFusedZeroSelection.pick].
     * apply and_intro;[eapply transitive;[exact be|unfold size;ArithmeticFusedZeroSelection.pick]|eapply transitive;[exact bt|exact dm]].
   + apply and_intro;[exact Y|apply and_intro;[get P|apply and_intro;apply reflexive]].
 - apply and_intro;assumption.
Qed.
Definition with_identity G N d n t u y I (M:derives G (conditions N)) (P:derives G (room N d)) (D:derives G (rawdata N d n t u))
 (Y:derives G (nf N n y)) (IB:derives G (Le I (lim d))) (ID:derives G (worker N Identity [n;I])) (IS:derives G (worker N EnvScope [n;n;I]))
 (O:derives G (ArithmeticFusedReverseSubstitution.determined N t u y)):derives G (worker N SubstituteForm [Zero;Zero;n;t;u;y]).
Proof.
 pose proof (prepare _ _ _ _ _ _ _ _ M P D Y IB ID IS) as f.
 pose proof (ArithmeticFusedReverseSubstitution.replay _ _ _ _ _ _ _ _ _ f O) as r.
 pose proof (and_left _ _ _ r) as byy.
 assert (bn:derives G (Le n d)) by (get D). assert (bu:derives G (Le u d)) by (get D). assert (bt:derives G (Le t d)) by (get D).
 eapply ArithmeticFusedReverseSubstitution.finish;[exact f|exact r|].
 eapply transitive with (t:=query SubstituteForm [Zero;Zero;d;d;d;ArithmeticFusedZeroReentry.size (size d)]);[mono|get P].
Qed.
Theorem single G N d n t u y (M:derives G (conditions N)) (P:derives G (room N d)) (D:derives G (rawdata N d n t u))
 (Y:derives G (nf N n y)) (O:derives G (ArithmeticFusedReverseSubstitution.determined N t u y)):
 derives G (worker N SubstituteForm [Zero;Zero;n;t;u;y]).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as m;rewrite conditions_rename in m.
 pose proof (renaming _ _ Datatypes.S P) as p;rewrite room_ren in p.
 pose proof (renaming _ _ Datatypes.S D) as dd;rewrite ArithmeticWorkerBodyZeroOutputs.data_rename in dd.
 pose proof (renaming _ _ Datatypes.S Y) as yy;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in yy.
 pose proof (renaming _ _ Datatypes.S O) as oo;rewrite ArithmeticFusedReverseSubstitution.determined_ren in oo.
 eapply ex_elim;[exact (ArithmeticFusedFlatIdentity.at_size G d _ _ _ _ n (original_model _ _ M)(worker_model _ _ M) ltac:(get P) ltac:(get P) ltac:(get D))|].
 unfold shift_formula;rewrite ArithmeticHereditaryFacts.fact_rename;cbn [map rename_term].
 eapply (with_identity _ (rename_parameters Datatypes.S N)(shift_term d)(shift_term n)(shift_term t)(shift_term u)(shift_term y)(Var 0));
 [apply under;exact m|apply under;exact p|apply under;exact dd|apply under;exact yy|unfold shift_term;rewrite <-ArithmeticVariableListBounds.limit_rename;eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|apply under;exact oo].
Qed.
End ArithmeticFusedFlatPreparation.
Print Assumptions ArithmeticFusedFlatPreparation.single.
