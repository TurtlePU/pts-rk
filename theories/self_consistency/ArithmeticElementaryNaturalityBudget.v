(** A constant elementary allowance for the public dependent-naturality
    capacities, independent of temporary witnesses and the input term fields. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax
 ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticCheckerFacts
 ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackSetup ArithmeticJointReadbackExport
 ArithmeticJointReadbackReplacementInput ArithmeticJointReadbackOutputPackage
 ArithmeticUniformRawInterchange ArithmeticRawInterchangeModelSyntax
 ArithmeticRawReplacementTotalSetup ArithmeticIteratedEnvironmentBounds
 ArithmeticIteratedEnvironmentSetup ArithmeticElementaryReplacementSquareSyntax
 ArithmeticElementarySubstitutionReadbackSyntax ArithmeticElementaryForwardCapacity
 ArithmeticElementaryReadbackNaturality ArithmeticElementaryNormalTypeNaturality
 ArithmeticHereditaryNormalSetup ArithmeticEnvironmentQuotationModels.
Module ArithmeticElementaryNaturalityBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Lemma template_subst B V M Q sigma : ArithmeticJointReadbackSetup.subst_parameters sigma
 (ArithmeticJointReadbackExport.template B V M Q)=
 ArithmeticJointReadbackExport.template (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Q).
Proof. unfold ArithmeticJointReadbackExport.template;rewrite ArithmeticJointReadbackInitialSetup.parameters_subst;reflexivity. Qed.
Lemma export_original_subst B V M Q sigma : subst_term sigma (ArithmeticJointReadbackExport.original B V M Q)=
 ArithmeticJointReadbackExport.original (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.syntax_bound (template_subst B V M Q sigma)). Qed.
Lemma export_normal_subst B V M Q sigma : subst_term sigma (ArithmeticJointReadbackExport.normal B V M Q)=
 ArithmeticJointReadbackExport.normal (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.normal_bound (template_subst B V M Q sigma)). Qed.
Lemma export_raw_subst B V M Q sigma : subst_term sigma (ArithmeticJointReadbackExport.raw B V M Q)=
 ArithmeticJointReadbackExport.raw (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Q).
Proof. exact (f_equal ArithmeticJointReadbackSetup.map_bound (template_subst B V M Q sigma)). Qed.
Lemma export_storage_subst B V M Q A sigma : subst_term sigma (ArithmeticJointReadbackExport.storage B V M Q A)=
 ArithmeticJointReadbackExport.storage (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Q) (subst_term sigma A).
Proof. unfold ArithmeticJointReadbackExport.storage;cbn [subst_term];rewrite ArithmeticJointReadbackOutputPackage.storage_subst,export_normal_subst;reflexivity. Qed.
Lemma original_subst B V M Y D sigma : subst_term sigma (ArithmeticElementaryReadbackNaturality.original B V M Y D)=
 ArithmeticElementaryReadbackNaturality.original (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Y) (subst_term sigma D).
Proof. unfold ArithmeticElementaryReadbackNaturality.original,ArithmeticElementaryReadbackNaturality.initial,ArithmeticElementaryReadbackNaturality.seed;
 rewrite export_original_subst,ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst;reflexivity. Qed.
Lemma normal_subst B V M Y D sigma : subst_term sigma (ArithmeticElementaryReadbackNaturality.normal B V M Y D)=
 ArithmeticElementaryReadbackNaturality.normal (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Y) (subst_term sigma D).
Proof. unfold ArithmeticElementaryReadbackNaturality.normal,ArithmeticElementaryReadbackNaturality.initial,ArithmeticElementaryReadbackNaturality.seed;
 rewrite export_normal_subst,ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst;reflexivity. Qed.
Lemma raw_subst B V M Y D sigma : subst_term sigma (ArithmeticElementaryReadbackNaturality.raw B V M Y D)=
 ArithmeticElementaryReadbackNaturality.raw (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Y) (subst_term sigma D).
Proof. unfold ArithmeticElementaryReadbackNaturality.raw,ArithmeticElementaryReadbackNaturality.initial,ArithmeticElementaryReadbackNaturality.seed;
 rewrite export_raw_subst,ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst;reflexivity. Qed.
Lemma storage_subst B V M Y D sigma : subst_term sigma (ArithmeticElementaryReadbackNaturality.storage B V M Y D)=
 ArithmeticElementaryReadbackNaturality.storage (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma Y) (subst_term sigma D).
Proof. unfold ArithmeticElementaryReadbackNaturality.storage,ArithmeticElementaryReadbackNaturality.initial,ArithmeticElementaryReadbackNaturality.seed,ArithmeticElementaryReadbackNaturality.bound;
 rewrite export_storage_subst,ArithmeticJointReadbackReplacementInput.base_subst,ArithmeticJointReadbackReplacementInput.seed_subst,ArithmeticJointReadbackReplacementInput.output_bound_subst;reflexivity. Qed.
Lemma raw_base_subst f sigma : subst_term sigma (ArithmeticUniformRawInterchange.base f)=ArithmeticUniformRawInterchange.base (fun z=>subst_term sigma (f z)).
Proof. unfold ArithmeticUniformRawInterchange.base;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma raw_basis_subst f P F g sigma : ArithmeticIteratedEnvironmentSetup.subst_parameters sigma (ArithmeticUniformRawInterchange.basis f P F g)=
 ArithmeticUniformRawInterchange.basis (fun z=>subst_term sigma (f z)) (subst_term sigma P) (subst_term sigma F) (fun z=>subst_term sigma (g z)).
Proof. unfold ArithmeticUniformRawInterchange.basis;rewrite ArithmeticIteratedEnvironmentBounds.instance_subst,raw_base_subst;reflexivity. Qed.
Lemma raw_whole_subst f P F g h sigma : ArithmeticRawReplacementTotalSetup.subst_parameters sigma (ArithmeticUniformRawInterchange.whole f P F g h)=
 ArithmeticUniformRawInterchange.whole (fun z=>subst_term sigma (f z)) (subst_term sigma P) (subst_term sigma F) (fun z=>subst_term sigma (g z)) (fun z=>subst_term sigma (h z)).
Proof.
 unfold ArithmeticUniformRawInterchange.whole.
 change (ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (ArithmeticIteratedEnvironmentSetup.subst_parameters sigma (ArithmeticUniformRawInterchange.basis f P F g))
 (subst_term sigma (h 0)) (subst_term sigma (h 1)) (subst_term sigma (h 2))=
 ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters
 (ArithmeticUniformRawInterchange.basis (fun z=>subst_term sigma (f z)) (subst_term sigma P) (subst_term sigma F) (fun z=>subst_term sigma (g z)))
 (subst_term sigma (h 0)) (subst_term sigma (h 1)) (subst_term sigma (h 2))).
 rewrite raw_basis_subst;reflexivity.
Qed.
Lemma raw_limit_subst f sigma : subst_term sigma (ArithmeticUniformRawInterchange.limit f)=ArithmeticUniformRawInterchange.limit (fun z=>subst_term sigma (f z)).
Proof. unfold ArithmeticUniformRawInterchange.limit;rewrite ArithmeticRawInterchangeModelSyntax.completion_size_subst,raw_whole_subst;reflexivity. Qed.
Lemma completion_subst f sigma : subst_term sigma (ArithmeticElementaryReplacementSquareSyntax.completion f)=ArithmeticElementaryReplacementSquareSyntax.completion (fun z=>subst_term sigma (f z)).
Proof. unfold ArithmeticElementaryReplacementSquareSyntax.completion;rewrite raw_limit_subst;reflexivity. Qed.
Lemma square_subst f V g sigma z : subst_term sigma (ArithmeticElementaryReplacementSquareSyntax.square f V g z)=
 ArithmeticElementaryReplacementSquareSyntax.square (fun i=>subst_term sigma (f i)) (subst_term sigma V) (fun i=>subst_term sigma (g i)) z.
Proof. unfold ArithmeticElementaryReplacementSquareSyntax.square;do 28 (destruct z as [|z];[cbn beta iota;rewrite ?completion_subst;reflexivity|]);reflexivity. Qed.
Lemma square_target_subst f sigma : subst_term sigma (ArithmeticElementaryReplacementSquareSyntax.target f)=ArithmeticElementaryReplacementSquareSyntax.target (fun z=>subst_term sigma (f z)).
Proof. unfold ArithmeticElementaryReplacementSquareSyntax.target;rewrite ArithmeticElementarySubstitutionReadbackSyntax.target_subst;
 apply ArithmeticElementarySubstitutionReadbackSyntax.target_ext;intro z;apply square_subst. Qed.
Lemma read_instance_subst f sigma z : subst_term sigma (ArithmeticElementaryReadbackNaturality.instance f z)=ArithmeticElementaryReadbackNaturality.instance (fun i=>subst_term sigma (f i)) z.
Proof. unfold ArithmeticElementaryReadbackNaturality.instance;do 33 (destruct z as [|z];[cbn beta iota;
 lazymatch goal with
 | |-subst_term _ (ArithmeticElementaryReadbackNaturality.storage _ _ _ _ _)=_=>apply storage_subst
 | |-subst_term _ (ArithmeticElementaryReadbackNaturality.original _ _ _ _ _)=_=>apply original_subst
 | |-subst_term _ (ArithmeticElementaryReadbackNaturality.normal _ _ _ _ _)=_=>apply normal_subst
 | |-subst_term _ (ArithmeticElementaryReadbackNaturality.raw _ _ _ _ _)=_=>apply raw_subst
 | |-subst_term _ (ArithmeticElementaryReadbackNaturality.bound _ _)=_=>apply ArithmeticJointReadbackReplacementInput.output_bound_subst
 | _=>reflexivity end|]);reflexivity. Qed.
Lemma target_subst f sigma : subst_term sigma (ArithmeticElementaryReadbackNaturality.target f)=ArithmeticElementaryReadbackNaturality.target (fun z=>subst_term sigma (f z)).
Proof. unfold ArithmeticElementaryReadbackNaturality.target;rewrite square_target_subst;
 apply ArithmeticElementaryReplacementSquareSyntax.target_ext;intro z;apply read_instance_subst. Qed.
Lemma capacity_subst f sigma : subst_term sigma (ArithmeticElementaryReadbackNaturality.capacity f)=ArithmeticElementaryReadbackNaturality.capacity (fun z=>subst_term sigma (f z)).
Proof. unfold ArithmeticElementaryReadbackNaturality.capacity,ArithmeticElementaryForwardCapacity.limit;rewrite ArithmeticTermTowerBounds.iterate_subst;cbn [subst_term];rewrite target_subst,normal_subst;reflexivity. Qed.

Definition settings B V M A:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters B V M A Zero Zero Zero Zero.
Definition fields B V M A:=ArithmeticElementaryNormalTypeNaturality.instance (settings B V M A) (fun _=>Zero) Zero Zero Zero Zero.
Lemma fields_subst B V M A sigma z : subst_term sigma (fields B V M A z)=fields (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma A) z.
Proof. unfold fields,ArithmeticElementaryNormalTypeNaturality.instance,settings;do 33 (destruct z as [|z];[cbn beta iota;try reflexivity;
 unfold ArithmeticElementaryNormalTypeNaturality.read_size,ArithmeticElementaryNormalTypeNaturality.env_size;
 rewrite ?ArithmeticEnvironmentQuotationModels.read_size_subst,?ArithmeticEnvironmentQuotationModels.env_size_subst;reflexivity|]);reflexivity. Qed.
Definition capacity B V M A:=ArithmeticElementaryReadbackNaturality.capacity (fields B V M A).
Definition target B V M A:=ArithmeticElementaryReadbackNaturality.target (fields B V M A).
Definition storage B V M A:=ArithmeticElementaryReadbackNaturality.storage B
 (ArithmeticEnvironmentQuotationModels.read_size V) M M (ArithmeticEnvironmentQuotationModels.env_size V A).
Definition budget B V M A:=Add (capacity B V M A) (Add (target B V M A)
 (Add (ArithmeticFiniteSetActions.capacity (Succ (target B V M A)))
 (Add (storage B V M A) (ArithmeticEnvironmentQuotationModels.cap V A)))).
Lemma capacity_fields Q f : ArithmeticElementaryNormalTypeNaturality.capacity Q f=
 capacity (ArithmeticHereditaryNormalSetup.syntax_bound Q) (ArithmeticHereditaryNormalSetup.normal_bound Q)
 (ArithmeticHereditaryNormalSetup.worker_bound Q) (ArithmeticHereditaryNormalSetup.entry_bound Q).
Proof. reflexivity. Qed.
Lemma target_fields Q f : ArithmeticElementaryNormalTypeNaturality.target Q f=
 target (ArithmeticHereditaryNormalSetup.syntax_bound Q) (ArithmeticHereditaryNormalSetup.normal_bound Q)
 (ArithmeticHereditaryNormalSetup.worker_bound Q) (ArithmeticHereditaryNormalSetup.entry_bound Q).
Proof. reflexivity. Qed.
Lemma public_target_subst B V M A sigma : subst_term sigma (target B V M A)=target (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma A).
Proof. unfold target;rewrite target_subst;apply ArithmeticElementaryReadbackNaturality.target_ext;intro z;apply fields_subst. Qed.
Lemma public_capacity_subst B V M A sigma : subst_term sigma (capacity B V M A)=capacity (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma A).
Proof. unfold capacity;rewrite capacity_subst;unfold ArithmeticElementaryReadbackNaturality.capacity.
 f_equal;f_equal.
Qed.
Lemma budget_subst B V M A sigma : subst_term sigma (budget B V M A)=budget (subst_term sigma B) (subst_term sigma V) (subst_term sigma M) (subst_term sigma A).
Proof. unfold budget,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite public_capacity_subst,!public_target_subst,ArithmeticEnvironmentQuotationModels.cap_subst.
 unfold storage;rewrite storage_subst,ArithmeticEnvironmentQuotationModels.read_size_subst,ArithmeticEnvironmentQuotationModels.env_size_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (budget (Var 0) (Var 1) (Var 2) (Var 3)).
Definition tower_bound G C B V M A
 (HB:derives G (Le B C)) (HV:derives G (Le V C)) (HM:derives G (Le M C)) (HA:derives G (Le A C)) :
 derives G (Le (budget B V M A) (ArithmeticTermTowerBounds.iterate fixed_height C)).
Proof.
 pose (sigma:=fun z=>match z with 0=>B|1=>V|2=>M|_=>A end).
 assert (HC:forall z,derives G (Le (sigma z) C)) by (intros [|[|[|z]]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (budget (Var 0) (Var 1) (Var 2) (Var 3)) G sigma C HC) as HR.
 rewrite budget_subst in HR;exact HR.
Defined.
Definition naturality_capacity G Q f C
 (HB:derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound Q) C))
 (HV:derives G (Le (ArithmeticHereditaryNormalSetup.normal_bound Q) C))
 (HM:derives G (Le (ArithmeticHereditaryNormalSetup.worker_bound Q) C))
 (HA:derives G (Le (ArithmeticHereditaryNormalSetup.entry_bound Q) C)) :
 derives G (Le (ArithmeticElementaryNormalTypeNaturality.capacity Q f) (ArithmeticTermTowerBounds.iterate fixed_height C)).
Proof. rewrite capacity_fields;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply tower_bound;assumption]. Defined.
End ArithmeticElementaryNaturalityBudget.
Print Assumptions ArithmeticElementaryNaturalityBudget.tower_bound.
Print Assumptions ArithmeticElementaryNaturalityBudget.naturality_capacity.
