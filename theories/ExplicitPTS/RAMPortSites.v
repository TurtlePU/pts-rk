From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit PRAMGeneratorMachine PRAMStaticSites PRAMGeneratorRules RAMGeneratorBridge NetPortSymbols NetCircuitSymbols NetCircuitPortTable RAMPortScalar RAMPortGenerator RAMPortGraph RAMPortAlgebra RAMPortInjection.
Import ListNotations.
Set Universe Polymorphism.
Lemma scripted_site roots r p:In r roots->PRAMStaticSites.known r p->In p(symbols_in roots).
Proof. intros R P;apply in_flat_map;exists r;auto. Qed.
Lemma unary_sites roots p e:In p(symbols_in roots)->In e(from_script p)->In e(entries roots).
Proof. intros P E;apply in_or_app;right;apply in_or_app;left;apply in_flat_map;exists p;auto. Qed.
Lemma enumerated roots r e:In r roots->entry_site r e->In e(entries roots).
Proof. intros R H;destruct e;try solve[apply in_or_app;left;cbn;tauto].
 all:try solve[apply unary_sites with(p:=p);[eapply scripted_site;eassumption|unfold from_script;apply in_or_app;left;cbn;tauto]].
 - apply unary_sites with(p:=select i);[eapply scripted_site;eassumption|cbn;tauto].
 - destruct H as [P Q];apply in_or_app;right;apply in_or_app;right;apply in_flat_map;exists yes;split;[eapply scripted_site;eassumption|apply in_map;eapply scripted_site;eassumption]. Qed.
Lemma enabled roots e:known roots e=true<->In e(entries roots).
Proof. unfold known;destruct(in_dec _ _ _);intuition congruence. Qed.
Lemma beginning_origin roots p:In(beginning p)(entries roots)->In p(symbols_in roots).
Proof. unfold entries;rewrite !in_app_iff;intros [X|[X|X]].
 - cbn [In] in X;intuition congruence.
 - apply in_flat_map in X as [q [Q X]];unfold from_script in X;apply in_app_or in X as [X|X];[cbn [In] in X;intuition congruence|destruct q;cbn in X;intuition congruence].
 - apply in_flat_map in X as [q [_ X]];apply in_map_iff in X as [z [X _]];discriminate. Qed.
Lemma legitimate roots c:Forall sealed roots->known roots c=true->PRAMGeneratorRules.installed c.
Proof. intros Scope E;apply enabled in E;destruct c;try exact I;destruct p;try exact I;apply beginning_origin in E;apply in_flat_map in E as [r [R P]];
 exact(proj1(Forall_forall _ _)(sealed_sites _ (proj1(Forall_forall _ _)Scope _ R)) _ P). Qed.
Lemma core_name roots c:In(common c)(RAMPortGenerator.names roots). Proof. apply in_or_app;left;apply in_map,NetCircuitSymbols.finite. Qed.
Lemma scalar_name roots c:In(scalar_symbol c)(RAMPortGenerator.names roots). Proof. apply in_or_app;right;apply in_or_app;left;apply in_map,RAMPortScalar.finite. Qed.
Lemma desk_name roots c:known roots c=true->In(desk c)(RAMPortGenerator.names roots) /\In(unwind c)(RAMPortGenerator.names roots).
Proof. intro H;apply enabled in H;unfold RAMPortGenerator.names;repeat rewrite in_app_iff;split;repeat first[right;left;apply in_map;exact H|right;apply in_map;exact H|right]. Qed.
Lemma returns_named roots:In returned(RAMPortGenerator.names roots) /\ In circuit_exit(RAMPortGenerator.names roots) /\ In scalar_exit(RAMPortGenerator.names roots).
Proof. unfold RAMPortGenerator.names;repeat rewrite in_app_iff;cbn [In];tauto. Qed.
Lemma unused {S:Set}pos ar (T:S->S->option(graph@{Set Set Set Set} S nat))k:rules_well_formed pos ar T k->forall p n,pos n=true->T p n=None.
Proof. intros Tvalid p n H;destruct(T p n)as [g|]eqn:E;[destruct(Tvalid _ _ _ E)as [_ [V _]];congruence|reflexivity]. Qed.
Lemma none_on_positive roots p n:positive n=true->RAMPortGenerator.table roots p n=None.
Proof. destruct n as [n| | | | | | | | ];try discriminate.
 - destruct p as [p| |c|r| | | | | ];[intro N;rewrite common_rule,(unused _ _ _ _ NetCircuitPortTable.signature _ _ N);reflexivity|..];
   destruct n as [k|op| | | | | | |o];try discriminate;try reflexivity;
   destruct k;try discriminate;reflexivity.
 - destruct p;try destruct s;try destruct s;reflexivity.
 - destruct p;try destruct s;try destruct s;reflexivity. Qed.
