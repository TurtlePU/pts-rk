(** Allocate the rank graph, the selected-occurrence graph and the graph of
    binder checks. Every declaration and occurrence uses these fixed tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentBounds ArithmeticSuccessorDeductions ArithmeticHereditaryNormalSetup
 ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticGuardedStampProgram
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarationTransport
 ArithmeticSelectedStampPrefixSupply ArithmeticSourceModelWitnesses ArithmeticTypingShiftSetup ArithmeticTypingOffsetParameters.
Module ArithmeticSelectedStampSupply.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticRankStampWitness.ArithmeticRankStampWitness
 ArithmeticSelectedStampStorage.ArithmeticSelectedStampStorage ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation comp:=ArithmeticSelectedStampPrefixSupply.compose.
Definition storage P:=cap (Succ (size P)).
Definition tables P Z V H:=And (Le Z (storage P)) (And (Le V (storage P)) (And (Le H (storage P)) (And (graph P Z) (graphs P V H)))).
Lemma tables_ren P Z V H f:rename_formula f (tables P Z V H)=tables (rename_parameters f P) (rename_term f Z) (rename_term f V) (rename_term f H).
Proof. unfold tables;cbn [rename_formula];rewrite graph_ren,graphs_ren;reflexivity. Qed.
Definition guard_table G P Z V A (BZ:derives G (Le Z (storage P))) (BV:derives G (Le V (storage P))) (ZG:derives G (graph P Z))
 (VG:derives G (ArithmeticSelectedStampProgram.model (size P) (syntax_table P) (Succ (syntax_bound P)) V))
 (go:forall J f H,ext G J f->derives J (tables (rename_parameters f P) (rename_term f Z) (rename_term f V) H)->derives J (rename_formula f A)):derives G A.
Proof. eapply ex_elim;[exact (ArithmeticGuardedStampProgram.exists_model G (size P) V (Succ (size P)))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D) end.
 eapply (go _ S (Var 0));[exact m|apply and_intro;[exact (m _ BZ)|apply and_intro;[exact (m _ BV)|apply and_intro;[eapply and_left;apply here|apply and_intro]]]].
 - pose proof (m _ ZG) as z;rewrite graph_ren in z;exact z.
 - apply and_intro;[pose proof (m _ VG) as v;rewrite ArithmeticSelectedStampProgram.model_rename in v;exact v|eapply and_right;apply here].
Defined.
Definition selection_table G P Z A (BZ:derives G (Le Z (storage P))) (ZG:derives G (graph P Z))
 (go:forall J f V H,ext G J f->derives J (tables (rename_parameters f P) (rename_term f Z) V H)->derives J (rename_formula f A)):derives G A.
Proof. eapply ex_elim;[exact (ArithmeticSelectedStampProgram.exists_model G (size P) (syntax_table P) (Succ (syntax_bound P)))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D) end.
 eapply (guard_table _ (rename_parameters S P) (shift_term Z) (Var 0));[exact (m _ BZ)|eapply and_left;apply here|
 pose proof (m _ ZG) as z;rewrite graph_ren in z;exact z|eapply and_right;apply here|].
 intros J f H v t;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold shift_term in t;rewrite rename_term_comp in t.
 assert (q:rename_parameters f (rename_parameters S P)=rename_parameters (fun i=>f(S i)) P).
 { unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;apply rename_term_comp. }
 rewrite q in t;eapply go;[exact (comp _ _ _ _ _ m v)|exact t]. Defined.
Definition all_tables G P A (go:forall J f Z V H,ext G J f->derives J (tables (rename_parameters f P) Z V H)->derives J (rename_formula f A)):derives G A.
Proof. eapply ex_elim;[exact (ArithmeticRankedRedexProgram.exists_model G (carrier P) (syntax_table P) (Succ (syntax_bound P)))|].
 match goal with |-derives (?D::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G D) end.
 eapply (selection_table _ (rename_parameters S P) (Var 0));[ |eapply and_right;apply here|].
 - eapply transitive;[eapply and_left;apply here|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone,small,reflexive].
 - intros J f V H v t;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   assert (q:rename_parameters f (rename_parameters S P)=rename_parameters (fun i=>f(S i)) P).
   { unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;apply rename_term_comp. }
   rewrite q in t;eapply go;[exact (comp _ _ _ _ _ m v)|exact t].
Defined.
Theorem supply G P A (M:derives G (conditions P))
 (go:forall J f S1 F Z V H,ext G J f->let Y:=rename_parameters f P in
 derives J (ArithmeticSelectedStampLeaves.ready (Settings Y F Z V H))->derives J (ArithmeticSelectedDeclarationHead.inputs S1 F Y)->
 derives J (ArithmeticSelectedStampPrefixSupply.space F Y)->derives J (tables Y Z V H)->derives J (rename_formula f A)):derives G A.
Proof. eapply (ArithmeticSelectedStampPrefixSupply.supply G P);[exact M|];intros K f S1 F m d p sp.
 eapply (all_tables K (rename_parameters f P));intros J q Z V H v t;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 assert (e:rename_parameters q (rename_parameters f P)=rename_parameters (fun i=>q(f i)) P).
 { unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro x;apply rename_term_comp. }
 pose proof (v _ d) as dd;rewrite ArithmeticSelectedDeclarationHead.inputs_ren,e in dd.
 pose proof (v _ p) as pp;rewrite ArithmeticSelectedDeclarationTransport.frame_ren,e in pp.
 pose proof (v _ sp) as ss;rewrite ArithmeticSelectedStampPrefixSupply.space_ren,e in ss.
 pose proof (v _ (m _ M)) as mm;rewrite ArithmeticDomainSyntax.rename_formula_comp,conditions_rename in mm;rewrite e in t.
 eapply go;[exact (comp _ _ _ _ _ m v)| |exact dd|exact ss|exact t].
 apply and_intro;[exact mm|apply and_intro;[|apply and_intro;[|exact pp]]];
 first [eapply and_left;do 3 eapply and_right;exact t|do 4 eapply and_right;exact t].
Qed.
End ArithmeticSelectedStampSupply.
Print Assumptions ArithmeticSelectedStampSupply.supply.
