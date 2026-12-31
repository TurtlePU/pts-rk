From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetControl NetCircuit PRAMGeneratorMachine PRAMGeneratorRules RAMGeneratorBridge NetPortSymbols NetCircuitSymbols NetCircuitPortTable RAMPortGraph RAMPortAlgebra RAMPortInjection RAMPortRuleIntegrity RAMPortScalar RAMPortGenerator RAMPortInstruction RAMPortSites.
Import ListNotations.
Set Universe Polymorphism.
Definition bound roots:=limit(RAMPortGenerator.names roots)(RAMPortGenerator.table roots).
Lemma output_row roots c h g:Forall sealed roots->output roots c h=Some g->known roots c=true /\
 Permutation(free_names g)(seq 0(S(NetWords.arity h+inputs c))) /\bound_linear g /\graph_arity aux g=true.
Proof. unfold output;intro S0;destruct(known roots c)eqn:K;try discriminate;destruct(PRAMGeneratorRules.rule c h) as [[[u xs]fs]|]eqn:R;try discriminate;
 intros E;inversion E;subst;destruct(linear_rules _ _ _ (legitimate _ _ S0 K) R)as [P [_ L]];
 destruct(structure((u,xs),fs)(NetWords.arity h+inputs c)L)as [F [B A]];split;[reflexivity|split;[|auto]];
 change(Permutation(free_names(launch var ((u,xs),fs)(var(NetWords.arity h+inputs c))))(seq 0(S(NetWords.arity h+inputs c))));rewrite F;replace(S(NetWords.arity h+inputs c))with((NetWords.arity h+inputs c)+1)by lia;rewrite seq_app;cbn [Nat.add seq];apply Permutation_app_tail,P. Qed.
Lemma scalar_polar x:positive(scalar_symbol x)=RAMPortScalar.positive x. Proof. destruct x;reflexivity. Qed.
Lemma scalar_aux x:aux(scalar_symbol x)=RAMPortScalar.aux x. Proof. destruct x;reflexivity. Qed.
Definition sound_row roots p n g:=intact positive aux p n g /\In p(RAMPortGenerator.names roots)/\In n(RAMPortGenerator.names roots).
Lemma core_row roots p n g:RAMPortGenerator.table roots(common p)(common n)=Some g->sound_row roots(common p)(common n)g.
Proof. rewrite common_rule;intro Q;split;[eapply inherit;[reflexivity|reflexivity|apply NetCircuitPortTable.signature|exact Q]|split;apply core_name]. Qed.
Lemma compute_row roots p n g:RAMPortGenerator.table roots(scalar_symbol p)(scalar_symbol n)=Some g->sound_row roots(scalar_symbol p)(scalar_symbol n)g.
Proof. rewrite scalar_rule;intro Q;split;[eapply inherit;[apply scalar_polar|apply scalar_aux|apply RAMPortScalar.signature|exact Q]|split;apply scalar_name]. Qed.
Lemma demand_row roots c h g:Forall sealed roots->output roots c h=Some g->sound_row roots(data h)(desk c)g.
Proof. intros S0 R;destruct(output_row _ _ _ _ S0 R)as [K [P [L A]]];split;[unfold intact;split;[reflexivity|split;[reflexivity|split;[|auto]]];cbn [aux NetCircuitSymbols.aux NetPortSymbols.aux];rewrite Nat.add_succ_r;exact P|split;[apply core_name|exact(proj1(desk_name _ _ K))]]. Qed.
Lemma unwind_row roots c g:Forall sealed roots->resume roots c=Some g->sound_row roots returned(unwind c)g.
Proof. intros Scope;unfold resume;destruct(waiting c&&known roots c)eqn:E;try discriminate;apply andb_true_iff in E as [W K];
 assert(N:In returned(RAMPortGenerator.names roots)/\In(unwind c)(RAMPortGenerator.names roots))by(split;[apply returns_named|apply desk_name;exact K]);intro X;split;[|exact N].
 destruct(peek c)eqn:V.
 - inversion X;subst;destruct c;try discriminate;unfold intact;repeat split;try reflexivity;apply Permutation_refl.
 - destruct(output_row _ _ _ _ Scope X)as [_ [P [L A]]];unfold intact;cbn [aux];rewrite V;auto. Qed.
Lemma relay_row roots p q:In p(RAMPortGenerator.names roots)->In q(RAMPortGenerator.names roots)->positive p=true->positive q=false->aux p=1->aux q=1->sound_row roots p q(value(var 0)(var 1)).
Proof. intros P Q H J A B;split;[unfold intact;rewrite H,J,A,B;repeat split;try reflexivity;constructor|auto]. Qed.
Ltac scalar_tag x:=lazymatch x with common(NetCircuitSymbols.Native ?v)=>constr:(Core v)|scalar_value=>constr:(RAMPortScalar.Value)
 |scalar_action ?c=>constr:(RAMPortScalar.Action c)|callback ?r=>constr:(RAMPortScalar.Callback r)end.
Ltac computation:=match goal with |-RAMPortGenerator.table ?roots ?p ?n=Some ?g->sound_row _ _ _ _=>let a:=scalar_tag p in let b:=scalar_tag n in exact(compute_row roots a b g)end.
Lemma every_row roots p n g:Forall sealed roots->RAMPortGenerator.table roots p n=Some g->sound_row roots p n g.
Proof. intro S0;destruct p as [p| |c|r| |e|e| | ],n as [n| |c'|r'| |e'|e'| | ];try solve[apply core_row|computation|discriminate|apply unwind_row,S0];
 try destruct p;try destruct n;try solve[computation|discriminate];
 try match goal with s:NetPortSymbols.symbol|-_=>destruct s end;try solve[computation|discriminate|apply demand_row,S0];intros E;inversion E;subst;
 apply relay_row;try reflexivity;first[apply core_name|apply returns_named|apply(scalar_name roots RAMPortScalar.Value)]. Qed.
Theorem signature roots:Forall sealed roots->rules_well_formed positive aux(RAMPortGenerator.table roots)(bound roots).
Proof. intros S0 p n g R;destruct(every_row roots p n g S0 R)as [[P [N [F [B A]]]][I J]];exact(conj P(conj N(conj F(conj B(conj A(limited (RAMPortGenerator.names roots)(RAMPortGenerator.table roots) p n g I J R)))))). Qed.
