(** Joint successful stage-zero substitution/checking histories. Source
    checking is reconstructed from the matched execution clauses; it is not
    supplied. Only replacement checking is an independent leaf input.

    The replacement is already lifted to the current cutoff, as in the
    existing raw Subst relation. Binders carry joint lift/checking evidence
    with the SAME replacement certificate and Boolean answer. Beta carries
    checked raw substitution squares, never target checking or Holds.

    Four families distinguish normal, atomic-neutral, atomic-selected and
    weak-head returns. Failure belongs to the independent raw execution
    history, not to an invented false checking conclusion. Motive U4 permits
    deriving Boolean guards and low preservation together. Availability and
    quantitative admission of these histories remain separate obligations. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationNativeTrace
  PositiveNormalizationLiftTrace SortedLambdaCheck NamedDependentInstantiation.
Import ListNotations.

Module PositiveNormalizationNativeSubstitution.
Import CommonCodes Core PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.

Definition Num := ResourceSourceLiftBinary.ResourceSourceLiftBinary.Num.
Definition Succ := ResourceSourceLiftBinary.ResourceSourceLiftBinary.Succ.
Definition IndexLift := ResourceSourceLiftIndex.ResourceSourceLiftIndex.Lift.
Definition Subst := ResourceSourceSubstitution.ResourceSourceSubstitution.Subst.
Definition LN := PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.LN.

Inductive kind := HN | HA | HM | HW.
Definition indices k :=
 [(0,C);(1,C);(2,C);(3,B);(4,C);(5,C);(6,C);(7,C);(8,B)] ++
 match k with HW=>[(9,C);(10,C)]|_=>[] end.
Definition predicate k := npis(indices k)(NSort 4).
Definition predicate_name k := match k with HN=>1000|HA=>1001|HM=>1002|HW=>1003 end.
Definition choose (pn pa pm pw:named) k := match k with HN=>pn|HA=>pa|HM=>pm|HW=>pw end.
Definition atn p k u du c t d t' d' e := napps p[k;u;du;c;t;d;t';d';e].
Definition atw p k u du c t d t' d' e v v' :=
 napps p[k;u;du;c;t;d;t';d';e;v;v'].

Inductive rule := hn_atomic | hn_selected | hn_lambda | hn_expand
 | ha_sort | ha_other | hm_selected | ha_product | ha_application
 | hw_beta | hw_function.
Definition rules := [hn_atomic;hn_selected;hn_lambda;hn_expand;ha_sort;ha_other;
 hm_selected;ha_product;ha_application;hw_beta;hw_function].
Definition rule_kind r := match r with
 |hn_atomic|hn_selected|hn_lambda|hn_expand=>HN
 |ha_sort|ha_other|ha_product|ha_application=>HA
 |hm_selected=>HM|hw_beta|hw_function=>HW end.
Definition method r := match r with
 |hn_atomic=>1010|hn_selected=>1011|hn_lambda=>1012|hn_expand=>1013
 |ha_sort=>1014|ha_other=>1015|hm_selected=>1016|ha_product=>1017
 |ha_application=>1018|hw_beta=>1019|hw_function=>1020 end.
Definition common := [(20,C);(21,C);(22,C);(23,B)].
Definition normal_type := PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_type KN.
Definition normal_value := PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace KN.
Definition normal_family := NClosed normal_value.
Definition args_with_families lift normal pn pa pm pw r := common ++ match r with
 |hn_atomic|hn_selected=>[(24,C);(25,C);(26,C);(27,C);(28,B);
   (60,atn(if match r with hn_atomic=>true|_=>false end then pa else pm)
     (NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 24)(NVar 25)(NVar 26)(NVar 27)(NVar 28))]
 |hn_lambda|ha_product=>[(24,C);(25,C);(26,C);(27,C);(28,C);(29,C);
   (30,C);(31,C);(32,C);(33,C);(34,B);(35,B);
   (50,Succ(NVar 20)(NVar 24));(51,napps lift[Atom NZero;NVar 21;NVar 25;NVar 22;NVar 23]);
   (60,atn pn(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 26)(NVar 30)(NVar 27)(NVar 31)(NVar 34));
   (61,atn pn(NVar 24)(NVar 25)(NVar 22)(NVar 23)(NVar 28)(NVar 32)(NVar 29)(NVar 33)(NVar 35))]
 |hn_expand=>[(24,C);(25,C);(26,C);(27,C);(28,C);(29,C);(30,C);(31,C);(32,B);(33,B);
   (60,atw pw(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 24)(NVar 25)(NVar 28)(NVar 29)(NVar 32)(NVar 26)(NVar 30));
   (61,atn pn(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 26)(NVar 27)(NVar 30)(NVar 31)(NVar 33))]
 |ha_sort=>[(24,C);(50,Num(NVar 24));(51,napps normal[NVar 21;NVar 22;NVar 23])]
 |ha_other=>[(24,C);(25,C);(50,IndexLift(NVar 20)(NVar 25)(NVar 24));
   (51,napps normal[NVar 21;NVar 22;NVar 23])]
 |hm_selected=>[(50,Num(NVar 20));(51,BranchingCarrier.BranchingCarrier.G(NVar 21));
   (52,napps normal[NVar 21;NVar 22;NVar 23])]
 |ha_application=>[(24,C);(25,C);(26,C);(27,C);(28,C);(29,C);(30,C);(31,C);(32,B);(33,B);
   (60,atn pa(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 24)(NVar 28)(NVar 25)(NVar 29)(NVar 32));
   (61,atn pn(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 26)(NVar 30)(NVar 27)(NVar 31)(NVar 33))]
 |hw_beta=>[(24,C);(25,C);(26,C);(27,C);(28,C);(29,C);(30,C);(31,C);
   (32,C);(33,C);(34,C);(35,C);(36,C);(37,C);(38,B);(39,B);
   (50,Succ(NVar 20)(NVar 24));(51,napps lift[Atom NZero;NVar 21;NVar 25;NVar 22;NVar 23]);
   (52,Subst(NVar 24)(NVar 25)(NVar 28)(NVar 29));
   (53,Subst(Atom NZero)(NVar 30)(NVar 28)(NVar 36));
   (54,Subst(Atom NZero)(NVar 31)(NVar 29)(NVar 37));
   (55,Subst(NVar 20)(NVar 21)(NVar 36)(NVar 37));
   (60,atn pn(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 26)(NVar 32)(NVar 27)(NVar 33)(NVar 38));
   (61,atn pn(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 30)(NVar 34)(NVar 31)(NVar 35)(NVar 39))]
 |hw_function=>[(24,C);(25,C);(26,C);(27,C);(28,C);(29,C);(30,C);(31,C);(32,B);
   (50,Subst(NVar 20)(NVar 21)(NVar 26)(NVar 27));
   (60,atw pw(NVar 20)(NVar 21)(NVar 22)(NVar 23)(NVar 24)(NVar 28)(NVar 25)(NVar 29)(NVar 32)(NVar 30)(NVar 31))]
 end.

Definition args_with lift := args_with_families lift normal_family.
Definition lift_family := NClosed(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace KN).
Definition args_from := args_with lift_family.

Definition result_tail r := match r with
 |hn_atomic=>[NVar 24;Unary CVar(NVar 25);NVar 26;Unary CVar(NVar 27);NVar 28]
 |hn_selected=>[NVar 24;Unary CVar(NVar 25);NVar 26;NVar 27;NVar 28]
 |hn_lambda=>[Binary TLam(NVar 26)(NVar 28);Binary CAbstraction(NVar 30)(NVar 32);
   Binary TLam(NVar 27)(NVar 29);Binary CAbstraction(NVar 31)(NVar 33);And(NVar 34)(NVar 35)]
 |hn_expand=>[NVar 24;Binary CConversion(NVar 25)(NVar 27);
   NVar 28;Binary CConversion(NVar 29)(NVar 31);And(NVar 32)(NVar 33)]
 |ha_sort=>[Unary TSort(NVar 24);Atom TSort;Unary TSort(NVar 24);Atom TSort;GuardedTables.GuardedTables.T]
 |ha_other=>[Unary TVar(NVar 24);Atom TVar;Unary TVar(NVar 25);Atom TVar;GuardedTables.GuardedTables.T]
 |hm_selected=>[Unary TVar(NVar 20);Atom TVar;NVar 21;NVar 22;NVar 23]
 |ha_product=>[Binary TPi(NVar 26)(NVar 28);Binary TPi(NVar 30)(NVar 32);
   Binary TPi(NVar 27)(NVar 29);Binary TPi(NVar 31)(NVar 33);And(NVar 34)(NVar 35)]
 |ha_application=>[Binary TApp(NVar 24)(NVar 26);Binary TApp(NVar 28)(NVar 30);
   Binary TApp(NVar 25)(NVar 27);Binary TApp(NVar 29)(NVar 31);And(NVar 32)(NVar 33)]
 |hw_beta=>[Binary TApp(Binary TLam(NVar 26)(NVar 28))(NVar 30);Binary SContract(NVar 32)(NVar 34);
   Binary TApp(Binary TLam(NVar 27)(NVar 29))(NVar 31);Binary SContract(NVar 33)(NVar 35);
   And(NVar 38)(NVar 39);NVar 36;NVar 37]
 |hw_function=>[Binary TApp(NVar 24)(NVar 26);Unary SAppLeft(NVar 28);
   Binary TApp(NVar 25)(NVar 27);Unary SAppLeft(NVar 29);NVar 32;
   Binary TApp(NVar 30)(NVar 26);Binary TApp(NVar 31)(NVar 27)] end.
Definition result_indices r := map NVar[20;21;22;23]++result_tail r.
Definition conclusion pn pa pm pw r := napps(choose pn pa pm pw(rule_kind r))(result_indices r).
Definition fields_with_families lift normal := [(1000,predicate HN);(1001,predicate HA);(1002,predicate HM);(1003,predicate HW)]++
 map(fun r=>(method r,npis(args_with_families lift normal(NVar 1000)(NVar 1001)(NVar 1002)(NVar 1003)r)
   (conclusion(NVar 1000)(NVar 1001)(NVar 1002)(NVar 1003)r)))rules.
Definition fields_with lift := fields_with_families lift normal_family.
Definition fields := fields_with lift_family.
Definition family_template_with_families lift normal k := nlams(indices k)(npis(fields_with_families lift normal)
 (napps(NVar(predicate_name k))(map(fun it=>NVar(fst it))(indices k)))).
Definition family_template lift := family_template_with_families lift normal_family.
Definition history_type k := close(npis(indices k)(NSort 18))(ltac:(destruct k;reflexivity)).
Definition history k := close(family_template lift_family k)(ltac:(destruct k;reflexivity)).
Definition use h := napps h(map NVar[1000;1001;1002;1003;1010;1011;1012;1013;1014;1015;1016;1017;1018;1019;1020]).
Definition recursive i := match i with 60|61=>true|_=>false end.
Definition constructor_args_with_families lift normal r := args_with_families lift normal
 (family_template_with_families lift normal HN)(family_template_with_families lift normal HA)
 (family_template_with_families lift normal HM)(family_template_with_families lift normal HW)r.
Definition constructor_args_with lift := constructor_args_with_families lift normal_family.
Definition constructor_args := constructor_args_with lift_family.
Definition constructor_type_template_with_families lift normal r := npis(constructor_args_with_families lift normal r)
 (conclusion(family_template_with_families lift normal HN)(family_template_with_families lift normal HA)
   (family_template_with_families lift normal HM)(family_template_with_families lift normal HW)r).
Definition constructor_type_template lift := constructor_type_template_with_families lift normal_family.
Definition constructor_template_with_families lift normal r := nlams
 (constructor_args_with_families lift normal r++fields_with_families lift normal)
 (napps(NVar(method r))(map(fun it=>let i:=fst it in
   if recursive i then use(NVar i)else NVar i)(constructor_args_with_families lift normal r))).
Definition constructor_template lift := constructor_template_with_families lift normal_family.
Definition constructor_type r := close(constructor_type_template lift_family r)(ltac:(destruct r;reflexivity)).
Definition constructor r := close(constructor_template lift_family r)(ltac:(destruct r;reflexivity)).
Definition constructor_rank r := match r with ha_sort|ha_other|hm_selected=>18|_=>19 end.

(** Check templates with the already-proved lifting and normal-checking
    families as typed parameters. Substitute the literal normal family under
    the remaining lifting parameter, then specialize lifting in term AND type.
    No operation law or endpoint checking theorem is an assumption. *)
Definition lift_type := PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_type KN.
Definition lift_value := PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace KN.
Definition open_term t : Term nat 1 := match assemble t[1100]with Some t=>t|None=>𝓤 0 end.
(** Inspect only assembly success; never normalize the assembled payload just
    to prove that the default branch is unused. *)
Definition open_scoped t := match assemble t[1100]with Some _=>true|None=>false end.
Lemma open_assembled t : open_scoped t=true -> assemble t[1100]=Some(open_term t).
Proof.
 unfold open_scoped,open_term;destruct(assemble t[1100]);[reflexivity|discriminate].
Qed.
Lemma fill_family_template k :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (family_template(NVar 1100)k)=family_template lift_family k.
Proof. destruct k;reflexivity. Qed.
Lemma fill_constructor_type_template r :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (constructor_type_template(NVar 1100)r)=constructor_type_template lift_family r.
Proof. destruct r;reflexivity. Qed.
Lemma fill_constructor_template r :
 NamedTemplates.NamedTemplates.substitute_named 1100 lift_value
  (constructor_template(NVar 1100)r)=constructor_template lift_family r.
Proof. destruct r;reflexivity. Qed.
Definition open2_term t : Term nat 2 := match assemble t[1101;1100]with Some t=>t|None=>𝓤 0 end.
Definition open2_scoped t := match assemble t[1101;1100]with Some _=>true|None=>false end.
Lemma open2_assembled t : open2_scoped t=true -> assemble t[1101;1100]=Some(open2_term t).
Proof.
 unfold open2_scoped,open2_term;destruct(assemble t[1101;1100]);[reflexivity|discriminate].
Qed.
Lemma fill_normal_family_template k :
 NamedTemplates.NamedTemplates.substitute_named 1101 normal_value
  (family_template_with_families(NVar 1100)(NVar 1101)k)=family_template(NVar 1100)k.
Proof. destruct k;reflexivity. Qed.
Lemma fill_normal_constructor_type_template r :
 NamedTemplates.NamedTemplates.substitute_named 1101 normal_value
  (constructor_type_template_with_families(NVar 1100)(NVar 1101)r)=constructor_type_template(NVar 1100)r.
Proof. destruct r;reflexivity. Qed.
Lemma fill_normal_constructor_template r :
 NamedTemplates.NamedTemplates.substitute_named 1101 normal_value
  (constructor_template_with_families(NVar 1100)(NVar 1101)r)=constructor_template(NVar 1100)r.
Proof. destruct r;reflexivity. Qed.
Theorem history_type_sorted k : Typed ε(history_type k)(𝓤 4).
Proof. destruct k;RkCheck.certify_with 4096. Qed.
Lemma generic_history_sorted k : Typed(ε & lift_type & lift_closed normal_type)
 (open2_term(family_template_with_families(NVar 1100)(NVar 1101)k))(lift_closed(history_type k)).
Proof. destruct k;RkCheck.certify_with 32768. Qed.
Lemma open_history_sorted k : Typed(ε & lift_type)
 (open_term(family_template(NVar 1100)k))(lift_closed(history_type k)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
  [1100](ε & lift_type)(family_template_with_families(NVar 1100)(NVar 1101)k)
  (NClosed(history_type k))1101 normal_value normal_type
  (open2_term(family_template_with_families(NVar 1100)(NVar 1101)k))(lift_closed(history_type k))).
 - apply open2_assembled;destruct k;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_normal_family_template;apply open_assembled;destruct k;lazy;reflexivity.
 - reflexivity.
 - exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KN).
 - apply generic_history_sorted.
Qed.
Theorem history_sorted k : Typed ε(history k)(history_type k).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (family_template(NVar 1100)k)(NClosed(history_type k))1100 lift_value lift_type
  (open_term(family_template(NVar 1100)k))(lift_closed(history_type k))).
 - apply open_assembled;destruct k;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_family_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - change (Some (lift_closed (history_type k)) = Some (history_type k)).
   now rewrite Structural.lift_closed_zero.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted KN).
 - apply open_history_sorted.
Qed.
Lemma generic_constructor_type_sorted r : Typed(ε & lift_type & lift_closed normal_type)
 (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))(𝓤(constructor_rank r)).
Proof. destruct r;RkCheck.certify_with 32768. Qed.
Lemma open_constructor_type_sorted r : Typed(ε & lift_type)
 (open_term(constructor_type_template(NVar 1100)r))(𝓤(constructor_rank r)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
  [1100](ε & lift_type)(constructor_type_template_with_families(NVar 1100)(NVar 1101)r)
  (NSort(constructor_rank r))1101 normal_value normal_type
  (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))(𝓤(constructor_rank r))).
 - apply open2_assembled;destruct r;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_normal_constructor_type_template;apply open_assembled;destruct r;lazy;reflexivity.
 - reflexivity.
 - exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KN).
 - apply generic_constructor_type_sorted.
Qed.
Theorem constructor_type_sorted r : Typed ε(constructor_type r)(𝓤(constructor_rank r)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (constructor_type_template(NVar 1100)r)(NSort(constructor_rank r))1100 lift_value lift_type
  (open_term(constructor_type_template(NVar 1100)r))(𝓤(constructor_rank r))).
 - apply open_assembled;destruct r;lazy;reflexivity.
 - reflexivity.
 - rewrite fill_constructor_type_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - reflexivity.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted KN).
 - apply open_constructor_type_sorted.
Qed.
Lemma generic_constructor_typed r : Typed(ε & lift_type & lift_closed normal_type)
 (open2_term(constructor_template_with_families(NVar 1100)(NVar 1101)r))
 (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r)).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  65536(open2_term(constructor_template_with_families(NVar 1100)(NVar 1101)r))
  (ε & lift_type & lift_closed normal_type)
  (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))(constructor_rank r)).
 - apply(Preservation.wf_cons 4).
   + apply(Preservation.wf_cons 4);[constructor|].
     exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_type_sorted KN).
   + change(Typed(ε & lift_type)(lift_closed normal_type)(lift_closed(𝓤 4))).
     apply Structural.lift_closed_typed.
     exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_type_sorted KN).
 - apply generic_constructor_type_sorted.
 - destruct r;time vm_compute;reflexivity.
Qed.
Lemma open_constructor_typed r : Typed(ε & lift_type)
 (open_term(constructor_template(NVar 1100)r))(open_term(constructor_type_template(NVar 1100)r)).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_context
  [1100](ε & lift_type)(constructor_template_with_families(NVar 1100)(NVar 1101)r)
  (constructor_type_template_with_families(NVar 1100)(NVar 1101)r)1101 normal_value normal_type
  (open2_term(constructor_template_with_families(NVar 1100)(NVar 1101)r))
  (open2_term(constructor_type_template_with_families(NVar 1100)(NVar 1101)r))).
 - apply open2_assembled;destruct r;lazy;reflexivity.
 - apply open2_assembled;destruct r;lazy;reflexivity.
 - rewrite fill_normal_constructor_template;apply open_assembled;destruct r;lazy;reflexivity.
 - rewrite fill_normal_constructor_type_template;apply open_assembled;destruct r;lazy;reflexivity.
 - exact(PositiveNormalizationNativeTrace.PositiveNormalizationNativeTrace.trace_sorted KN).
 - apply generic_constructor_typed.
Qed.
Theorem constructor_typed r : Typed ε(constructor r)(constructor_type r).
Proof.
 eapply(NamedDependentInstantiation.NamedDependentInstantiation.instantiate_closed_dependent
  (constructor_template(NVar 1100)r)(constructor_type_template(NVar 1100)r)1100 lift_value lift_type
  (open_term(constructor_template(NVar 1100)r))(open_term(constructor_type_template(NVar 1100)r))).
 - apply open_assembled;destruct r;lazy;reflexivity.
 - apply open_assembled;destruct r;lazy;reflexivity.
 - rewrite fill_constructor_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - rewrite fill_constructor_type_template,NamedTemplates.NamedTemplates.assemble_evaluate.
   apply NamedTemplates.NamedTemplates.close_evaluate.
 - exact(PositiveNormalizationLiftTrace.PositiveNormalizationLiftTrace.trace_sorted KN).
 - apply open_constructor_typed.
Qed.
End PositiveNormalizationNativeSubstitution.
Print Assumptions PositiveNormalizationNativeSubstitution.history_sorted.
Print Assumptions PositiveNormalizationNativeSubstitution.constructor_type_sorted.
Print Assumptions PositiveNormalizationNativeSubstitution.constructor_typed.
