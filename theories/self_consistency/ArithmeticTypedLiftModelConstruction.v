(** EA constructs all fifty-three tables of the joint binder-lift setup.
    Every witness is supplied by a proved finite-model constructor. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticFiniteSetActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticHereditaryNormalSetup ArithmeticTypingShiftSetup ArithmeticTypedLiftSetup ArithmeticWorkerConstructionSetup ArithmeticTypedLiftModelLimits ArithmeticTypedLiftModelActions ArithmeticTypedLiftModelSyntax ArithmeticTypedModelSyntax ArithmeticTypedModels ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelSyntax ArithmeticWorkerConstructionModelSyntax ArithmeticWorkerConstructionModels.
Module ArithmeticTypedLiftModelConstruction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticTypedLiftModelLimits.ArithmeticTypedLiftModelLimits ArithmeticTypedLiftModelActions.ArithmeticTypedLiftModelActions ArithmeticTypedLiftModelSyntax.ArithmeticTypedLiftModelSyntax.
Definition old_models P :=ArithmeticHereditaryNormalSetup.conditions P.
Lemma old_models_rename P  f : rename_formula f (old_models P )=old_models (ArithmeticHereditaryNormalSetup.rename_parameters f P) .
Proof. unfold old_models;rewrite ?ArithmeticHereditaryNormalSetup.conditions_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition source_package P v0 v1:=ArithmeticTypingShiftModelSyntax.package (source_seed P) v0 v1.
Lemma source_package_rename P v0 v1 f : rename_formula f (source_package P v0 v1)=source_package (ArithmeticHereditaryNormalSetup.rename_parameters f P) (rename_term f v0) (rename_term f v1).
Proof. unfold source_package;rewrite ?ArithmeticTypingShiftModelSyntax.package_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10:=ArithmeticTypingShiftSetup.conditions (source_parameter P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10).
Lemma source_models_rename P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 f : rename_formula f (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10)=source_models (ArithmeticHereditaryNormalSetup.rename_parameters f P) (rename_term f v0) (rename_term f v1) (rename_term f v2) (rename_term f v3) (rename_term f v4) (rename_term f v5) (rename_term f v6) (rename_term f v7) (rename_term f v8) (rename_term f v9) (rename_term f v10).
Proof. unfold source_models;rewrite ?ArithmeticTypingShiftSetup.conditions_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition enlarged_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14:=ArithmeticHereditaryNormalSetup.conditions (enlarged_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14).
Lemma enlarged_models_rename P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 f : rename_formula f (enlarged_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14)=enlarged_models (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f v0) (rename_term f v1) (rename_term f v2) (rename_term f v3) (rename_term f v4) (rename_term f v5) (rename_term f v6) (rename_term f v7) (rename_term f v8) (rename_term f v9) (rename_term f v10) (rename_term f v11) (rename_term f v12) (rename_term f v13) (rename_term f v14).
Proof. unfold enlarged_models;rewrite ?ArithmeticHereditaryNormalSetup.conditions_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition worker_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33:=ArithmeticWorkerConstructionSetup.conditions (worker_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33).
Lemma worker_models_rename P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 f : rename_formula f (worker_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33)=worker_models (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f v0) (rename_term f v1) (rename_term f v2) (rename_term f v3) (rename_term f v4) (rename_term f v5) (rename_term f v6) (rename_term f v7) (rename_term f v8) (rename_term f v9) (rename_term f v10) (rename_term f v11) (rename_term f v12) (rename_term f v13) (rename_term f v14) (rename_term f v15) (rename_term f v16) (rename_term f v17) (rename_term f v18) (rename_term f v19) (rename_term f v20) (rename_term f v21) (rename_term f v22) (rename_term f v23) (rename_term f v24) (rename_term f v25) (rename_term f v26) (rename_term f v27) (rename_term f v28) (rename_term f v29) (rename_term f v30) (rename_term f v31) (rename_term f v32) (rename_term f v33).
Proof. unfold worker_models;rewrite ?ArithmeticWorkerConstructionSetup.conditions_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition target_package P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35:=ArithmeticTypingShiftModelSyntax.package (target_seed P (worker_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33)) v34 v35.
Lemma target_package_rename P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 f : rename_formula f (target_package P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35)=target_package (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f v0) (rename_term f v1) (rename_term f v2) (rename_term f v3) (rename_term f v4) (rename_term f v5) (rename_term f v6) (rename_term f v7) (rename_term f v8) (rename_term f v9) (rename_term f v10) (rename_term f v11) (rename_term f v12) (rename_term f v13) (rename_term f v14) (rename_term f v15) (rename_term f v16) (rename_term f v17) (rename_term f v18) (rename_term f v19) (rename_term f v20) (rename_term f v21) (rename_term f v22) (rename_term f v23) (rename_term f v24) (rename_term f v25) (rename_term f v26) (rename_term f v27) (rename_term f v28) (rename_term f v29) (rename_term f v30) (rename_term f v31) (rename_term f v32) (rename_term f v33) (rename_term f v34) (rename_term f v35).
Proof. unfold target_package;rewrite ?ArithmeticTypingShiftModelSyntax.package_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44:=ArithmeticTypingShiftSetup.conditions (target_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44).
Lemma target_models_rename P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 f : rename_formula f (target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44)=target_models (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f v0) (rename_term f v1) (rename_term f v2) (rename_term f v3) (rename_term f v4) (rename_term f v5) (rename_term f v6) (rename_term f v7) (rename_term f v8) (rename_term f v9) (rename_term f v10) (rename_term f v11) (rename_term f v12) (rename_term f v13) (rename_term f v14) (rename_term f v15) (rename_term f v16) (rename_term f v17) (rename_term f v18) (rename_term f v19) (rename_term f v20) (rename_term f v21) (rename_term f v22) (rename_term f v23) (rename_term f v24) (rename_term f v25) (rename_term f v26) (rename_term f v27) (rename_term f v28) (rename_term f v29) (rename_term f v30) (rename_term f v31) (rename_term f v32) (rename_term f v33) (rename_term f v34) (rename_term f v35) (rename_term f v36) (rename_term f v37) (rename_term f v38) (rename_term f v39) (rename_term f v40) (rename_term f v41) (rename_term f v42) (rename_term f v43) (rename_term f v44).
Proof. unfold target_models;rewrite ?ArithmeticTypingShiftSetup.conditions_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition new_source_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48:=ArithmeticHereditaryNormalSetup.conditions (new_source_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48).
Lemma new_source_models_rename P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 f : rename_formula f (new_source_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48)=new_source_models (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f v0) (rename_term f v1) (rename_term f v2) (rename_term f v3) (rename_term f v4) (rename_term f v5) (rename_term f v6) (rename_term f v7) (rename_term f v8) (rename_term f v9) (rename_term f v10) (rename_term f v11) (rename_term f v12) (rename_term f v13) (rename_term f v14) (rename_term f v15) (rename_term f v16) (rename_term f v17) (rename_term f v18) (rename_term f v19) (rename_term f v20) (rename_term f v21) (rename_term f v22) (rename_term f v23) (rename_term f v24) (rename_term f v25) (rename_term f v26) (rename_term f v27) (rename_term f v28) (rename_term f v29) (rename_term f v30) (rename_term f v31) (rename_term f v32) (rename_term f v33) (rename_term f v34) (rename_term f v35) (rename_term f v36) (rename_term f v37) (rename_term f v38) (rename_term f v39) (rename_term f v40) (rename_term f v41) (rename_term f v42) (rename_term f v43) (rename_term f v44) (rename_term f v45) (rename_term f v46) (rename_term f v47) (rename_term f v48).
Proof. unfold new_source_models;rewrite ?ArithmeticHereditaryNormalSetup.conditions_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition new_target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52:=ArithmeticHereditaryNormalSetup.conditions (new_target_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52).
Lemma new_target_models_rename P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52 f : rename_formula f (new_target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52)=new_target_models (ArithmeticHereditaryNormalSetup.rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f v0) (rename_term f v1) (rename_term f v2) (rename_term f v3) (rename_term f v4) (rename_term f v5) (rename_term f v6) (rename_term f v7) (rename_term f v8) (rename_term f v9) (rename_term f v10) (rename_term f v11) (rename_term f v12) (rename_term f v13) (rename_term f v14) (rename_term f v15) (rename_term f v16) (rename_term f v17) (rename_term f v18) (rename_term f v19) (rename_term f v20) (rename_term f v21) (rename_term f v22) (rename_term f v23) (rename_term f v24) (rename_term f v25) (rename_term f v26) (rename_term f v27) (rename_term f v28) (rename_term f v29) (rename_term f v30) (rename_term f v31) (rename_term f v32) (rename_term f v33) (rename_term f v34) (rename_term f v35) (rename_term f v36) (rename_term f v37) (rename_term f v38) (rename_term f v39) (rename_term f v40) (rename_term f v41) (rename_term f v42) (rename_term f v43) (rename_term f v44) (rename_term f v45) (rename_term f v46) (rename_term f v47) (rename_term f v48) (rename_term f v49) (rename_term f v50) (rename_term f v51) (rename_term f v52).
Proof. unfold new_target_models;rewrite ?ArithmeticHereditaryNormalSetup.conditions_rename,?source_seed_rename,?target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename;reflexivity. Qed.
Definition after_8 G P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52
 (HP:derives G (old_models P ))
 (HS:derives G (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))
 (HV:derives G (worker_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))
 (HT:derives G (target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44))
 (HJ:derives G (new_source_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48))
 (HK:derives G (new_target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52))
: derives G (stage_8 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48 v49 v50 v51 v52).
Proof.
 unfold stage_8,point;apply ready;assumption.
Defined.
Definition after_7 G P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48
 (HP:derives G (old_models P ))
 (HS:derives G (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))
 (HV:derives G (worker_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))
 (HT:derives G (target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44))
 (HJ:derives G (new_source_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48))
: derives G (stage_7 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48).
Proof.
 pose proof (push 4 (bound_7 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof (push 4 (bound_7 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48) G _ HS) as PHS;unfold raise in PHS;rewrite source_models_rename in PHS.
 pose proof (push 4 (bound_7 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48) G _ HV) as PHV;unfold raise in PHV;rewrite worker_models_rename in PHV.
 pose proof (push 4 (bound_7 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48) G _ HT) as PHT;unfold raise in PHT;rewrite target_models_rename in PHT.
 pose proof (push 4 (bound_7 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45 v46 v47 v48) G _ HJ) as PHJ;unfold raise in PHJ;rewrite new_source_models_rename in PHJ.
 pose proof (ArithmeticTypedModels.construct G (new_target_seed (target_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44) (worker_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))) as HE;unfold ArithmeticTypedModelSyntax.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_7;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_8 _ (ArithmeticHereditaryNormalSetup.up_parameters 4 P) (ArithmeticHereditaryNormalSetup.up_parameters 4 Q) (up 4 v0) (up 4 v1) (up 4 v2) (up 4 v3) (up 4 v4) (up 4 v5) (up 4 v6) (up 4 v7) (up 4 v8) (up 4 v9) (up 4 v10) (up 4 v11) (up 4 v12) (up 4 v13) (up 4 v14) (up 4 v15) (up 4 v16) (up 4 v17) (up 4 v18) (up 4 v19) (up 4 v20) (up 4 v21) (up 4 v22) (up 4 v23) (up 4 v24) (up 4 v25) (up 4 v26) (up 4 v27) (up 4 v28) (up 4 v29) (up 4 v30) (up 4 v31) (up 4 v32) (up 4 v33) (up 4 v34) (up 4 v35) (up 4 v36) (up 4 v37) (up 4 v38) (up 4 v39) (up 4 v40) (up 4 v41) (up 4 v42) (up 4 v43) (up 4 v44) (up 4 v45) (up 4 v46) (up 4 v47) (up 4 v48) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply under;exact PHS.
 - apply under;exact PHV.
 - apply under;exact PHT.
 - apply under;exact PHJ.
 - apply ArithmeticTypedModelSyntax.ready;apply here.
Defined.
Definition after_6 G P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44
 (HP:derives G (old_models P ))
 (HS:derives G (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))
 (HV:derives G (worker_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))
 (HT:derives G (target_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44))
: derives G (stage_6 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44).
Proof.
 pose proof (push 4 (bound_6 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof (push 4 (bound_6 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44) G _ HS) as PHS;unfold raise in PHS;rewrite source_models_rename in PHS.
 pose proof (push 4 (bound_6 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44) G _ HV) as PHV;unfold raise in PHV;rewrite worker_models_rename in PHV.
 pose proof (push 4 (bound_6 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44) G _ HT) as PHT;unfold raise in PHT;rewrite target_models_rename in PHT.
 pose proof (ArithmeticTypedModels.construct G (new_source_seed (source_parameter P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) (worker_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))) as HE;unfold ArithmeticTypedModelSyntax.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_6;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_7 _ (ArithmeticHereditaryNormalSetup.up_parameters 4 P) (ArithmeticHereditaryNormalSetup.up_parameters 4 Q) (up 4 v0) (up 4 v1) (up 4 v2) (up 4 v3) (up 4 v4) (up 4 v5) (up 4 v6) (up 4 v7) (up 4 v8) (up 4 v9) (up 4 v10) (up 4 v11) (up 4 v12) (up 4 v13) (up 4 v14) (up 4 v15) (up 4 v16) (up 4 v17) (up 4 v18) (up 4 v19) (up 4 v20) (up 4 v21) (up 4 v22) (up 4 v23) (up 4 v24) (up 4 v25) (up 4 v26) (up 4 v27) (up 4 v28) (up 4 v29) (up 4 v30) (up 4 v31) (up 4 v32) (up 4 v33) (up 4 v34) (up 4 v35) (up 4 v36) (up 4 v37) (up 4 v38) (up 4 v39) (up 4 v40) (up 4 v41) (up 4 v42) (up 4 v43) (up 4 v44) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply under;exact PHS.
 - apply under;exact PHV.
 - apply under;exact PHT.
 - apply ArithmeticTypedModelSyntax.ready;apply here.
Defined.
Definition after_5 G P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35
 (HP:derives G (old_models P ))
 (HS:derives G (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))
 (HV:derives G (worker_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))
 (TP:derives G (target_package P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35))
: derives G (stage_5 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35).
Proof.
 pose proof (push 9 (bound_5 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof (push 9 (bound_5 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35) G _ HS) as PHS;unfold raise in PHS;rewrite source_models_rename in PHS.
 pose proof (push 9 (bound_5 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35) G _ HV) as PHV;unfold raise in PHV;rewrite worker_models_rename in PHV.
 pose proof TP as HE;unfold target_package,ArithmeticTypingShiftModelSyntax.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_5;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_6 _ (ArithmeticHereditaryNormalSetup.up_parameters 9 P) (ArithmeticHereditaryNormalSetup.up_parameters 9 Q) (up 9 v0) (up 9 v1) (up 9 v2) (up 9 v3) (up 9 v4) (up 9 v5) (up 9 v6) (up 9 v7) (up 9 v8) (up 9 v9) (up 9 v10) (up 9 v11) (up 9 v12) (up 9 v13) (up 9 v14) (up 9 v15) (up 9 v16) (up 9 v17) (up 9 v18) (up 9 v19) (up 9 v20) (up 9 v21) (up 9 v22) (up 9 v23) (up 9 v24) (up 9 v25) (up 9 v26) (up 9 v27) (up 9 v28) (up 9 v29) (up 9 v30) (up 9 v31) (up 9 v32) (up 9 v33) (up 9 v34) (up 9 v35) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply under;exact PHS.
 - apply under;exact PHV.
 - apply here.
Defined.
Definition after_4 G P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33
 (HP:derives G (old_models P ))
 (HS:derives G (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))
 (HV:derives G (worker_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))
: derives G (stage_4 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33).
Proof.
 pose proof (push 2 (bound_4 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof (push 2 (bound_4 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33) G _ HS) as PHS;unfold raise in PHS;rewrite source_models_rename in PHS.
 pose proof (push 2 (bound_4 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33) G _ HV) as PHV;unfold raise in PHV;rewrite worker_models_rename in PHV.
 pose proof (ArithmeticTypingShiftAllModels.construct G (target_seed P (worker_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33))) as HE;unfold ArithmeticTypingShiftAllModels.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_4;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_5 _ (ArithmeticHereditaryNormalSetup.up_parameters 2 P) (ArithmeticHereditaryNormalSetup.up_parameters 2 Q) (up 2 v0) (up 2 v1) (up 2 v2) (up 2 v3) (up 2 v4) (up 2 v5) (up 2 v6) (up 2 v7) (up 2 v8) (up 2 v9) (up 2 v10) (up 2 v11) (up 2 v12) (up 2 v13) (up 2 v14) (up 2 v15) (up 2 v16) (up 2 v17) (up 2 v18) (up 2 v19) (up 2 v20) (up 2 v21) (up 2 v22) (up 2 v23) (up 2 v24) (up 2 v25) (up 2 v26) (up 2 v27) (up 2 v28) (up 2 v29) (up 2 v30) (up 2 v31) (up 2 v32) (up 2 v33) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply under;exact PHS.
 - apply under;exact PHV.
 - apply here.
Defined.
Definition after_3 G P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
 (HP:derives G (old_models P ))
 (HS:derives G (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))
 (HQ:derives G (enlarged_models P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14))
: derives G (stage_3 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14).
Proof.
 pose proof (push 19 (bound_3 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof (push 19 (bound_3 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14) G _ HS) as PHS;unfold raise in PHS;rewrite source_models_rename in PHS.
 pose proof (ArithmeticWorkerConstructionModels.construct G (enlarged_parameter P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14) HQ) as HE;unfold ArithmeticWorkerConstructionModelSyntax.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_3;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_4 _ (ArithmeticHereditaryNormalSetup.up_parameters 19 P) (ArithmeticHereditaryNormalSetup.up_parameters 19 Q) (up 19 v0) (up 19 v1) (up 19 v2) (up 19 v3) (up 19 v4) (up 19 v5) (up 19 v6) (up 19 v7) (up 19 v8) (up 19 v9) (up 19 v10) (up 19 v11) (up 19 v12) (up 19 v13) (up 19 v14) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply under;exact PHS.
 - apply here.
Defined.
Definition after_2 G P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
 (HP:derives G (old_models P ))
 (HS:derives G (source_models P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))
: derives G (stage_2 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10).
Proof.
 pose proof (push 4 (bound_2 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof (push 4 (bound_2 P Q v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) G _ HS) as PHS;unfold raise in PHS;rewrite source_models_rename in PHS.
 pose proof (ArithmeticTypedModels.construct G (enlarged_seed P Q (source_parameter P v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10))) as HE;unfold ArithmeticTypedModelSyntax.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_2;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_3 _ (ArithmeticHereditaryNormalSetup.up_parameters 4 P) (ArithmeticHereditaryNormalSetup.up_parameters 4 Q) (up 4 v0) (up 4 v1) (up 4 v2) (up 4 v3) (up 4 v4) (up 4 v5) (up 4 v6) (up 4 v7) (up 4 v8) (up 4 v9) (up 4 v10) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply under;exact PHS.
 - apply ArithmeticTypedModelSyntax.ready;apply here.
Defined.
Definition after_1 G P Q v0 v1
 (HP:derives G (old_models P ))
 (SP:derives G (source_package P v0 v1))
: derives G (stage_1 P Q v0 v1).
Proof.
 pose proof (push 9 (bound_1 P v0 v1) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof SP as HE;unfold source_package,ArithmeticTypingShiftModelSyntax.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_1;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_2 _ (ArithmeticHereditaryNormalSetup.up_parameters 9 P) (ArithmeticHereditaryNormalSetup.up_parameters 9 Q) (up 9 v0) (up 9 v1) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply here.
Defined.
Definition after_0 G P Q
 (HP:derives G (old_models P ))
: derives G (stage_0 P Q ).
Proof.
 pose proof (push 2 (bound_0 P ) G _ HP) as PHP;unfold raise in PHP;rewrite old_models_rename in PHP.
 pose proof (ArithmeticTypingShiftAllModels.construct G (source_seed P)) as HE;unfold ArithmeticTypingShiftAllModels.package in HE.
 unfold up,ArithmeticHereditaryNormalSetup.up_parameters in HE;rewrite ?source_seed_rename,?enlarged_seed_rename,?target_seed_rename,?new_source_seed_rename,?new_target_seed_rename,?source_parameter_rename,?enlarged_parameter_rename,?worker_parameter_rename,?target_parameter_rename,?new_source_parameter_rename,?new_target_parameter_rename in HE.
 unfold stage_0;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply (after_1 _ (ArithmeticHereditaryNormalSetup.up_parameters 2 P) (ArithmeticHereditaryNormalSetup.up_parameters 2 Q) (Var 1) (Var 0)).
 - apply under;exact PHP.
 - apply here.
Defined.
Definition construct G P Q (HP:derives G (ArithmeticHereditaryNormalSetup.conditions P)) :
 derives G (package P Q).
Proof. apply after_0;exact HP. Defined.
End ArithmeticTypedLiftModelConstruction.
Print Assumptions ArithmeticTypedLiftModelConstruction.construct.
