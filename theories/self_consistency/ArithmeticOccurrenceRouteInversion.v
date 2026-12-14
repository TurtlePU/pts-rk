(** Expose the last action in an actual occurrence route. Opcode separation
    recovers a genuine raw substitution for a copy, together with its stamp
    copy; a sweep points to the genuine lifted graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticPositiveSyntax ArithmeticFiniteRelationConsequences ArithmeticHornClosureLaws ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFactTransport ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceRouteInversion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticOccurrenceRoutes.ArithmeticOccurrenceRoutes.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation prev:=ArithmeticOccurrenceRouteSteps.previous.
Local Abbreviation cp:=ArithmeticOccurrenceRouteSteps.copied.
Local Abbreviation sw:=ArithmeticOccurrenceRouteSteps.swept.
Local Abbreviation ar:=ArithmeticOccurrenceRouteSteps.arity.
Definition alternatives G p op xs (M:derives G (tables p))(O:derives G (raw (p 1)(Succ(p 0)) op xs)):derives G (branches p op xs).
Proof. unfold branches,program_at;rewrite !ArithmeticHornClosureLaws.instance_formula;eapply (ArithmeticFiniteRelationConsequences.invert G (relation (p 0)(p 2)(Succ(p 3))(p 4)(Succ(p 5))(p 6)(Succ(p 7))));[constructor;[apply operator_bounded|constructor;apply operator_bounded]|exact M|eapply and_left;exact O|eapply and_right;exact O]. Defined.
Definition no_proxy:plan Tree [proxy] [].
Proof. eapply discard;[reflexivity|discriminate|constructor]. Defined.
Definition no_copy:plan Substitute [step Copy] [].
Proof. eapply discard;[reflexivity|discriminate|constructor]. Defined.
Definition no_sweep:plan Substitute [step Start;step Sweep] [].
Proof. repeat (eapply discard;[reflexivity|discriminate|]);constructor. Defined.
Definition recover G p k x t u (M:derives G (tables p))(O:derives G (raw (p 1)(Succ(p 0)) Substitute [k;x;t;u])):derives G (raw (p 2)(Succ(p 3)) Substitute [k;x;t;u]).
Proof.
 eapply or_elim;[exact (alternatives G p _ _ M O)| |eapply or_elim;[apply here|apply false_elim;exact (prune _ _ _ no_copy _ _ _ _ _ _ [k;x;t;u] (here _ _))|apply false_elim;exact (prune _ _ _ no_sweep _ _ _ _ _ _ [k;x;t;u] (here _ _))]].
 eapply (run [proxy] _ (p 0)(p 2)(Succ(p 3))(p 1)(Succ(p 0))(invoke Substitute [k;x;t;u]));[split;[|exact tt]|apply here].
 unfold branch,raise;rewrite ArithmeticCheckerFacts.fact_rename.
 match goal with |-derives ?D _=>assert (E:forall i,derives D (Eq (nth i [Var 0;Var 1;Var 2;Var 3] Zero)(up 4 (nth i [k;x;t;u] Zero)))) by (intro i;exact (argument D proxy (p 2)(Succ(p 3))(p 1)(Succ(p 0)) Substitute [Var 0;Var 1;Var 2;Var 3] [k;x;t;u] i eq_refl (here _ _))) end.
 eapply ArithmeticFactTransport.transport;[|exact (external_premise _ proxy (p 2)(Succ(p 3))(p 1)(Succ(p 0))(invoke Substitute [k;x;t;u]) 0 Substitute [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _))].
 repeat first [split|exact tt|exact (E 0)|exact (E 1)|exact (E 2)|exact (E 3)].
Defined.
Definition data (p:fs) k s:=match k with Start=>Eq Zero Zero|Sweep=>And (prev k p s)(sw p s)|Copy=>And (prev k p s)(cp p s) end.
Definition base (p:fs) k:=match k with Copy=>p 4|_=>p 6 end.
Definition limit (p:fs) k:=match k with Copy=>p 5|_=>p 7 end.
Definition callback G p xs X:=forall K f,ext G K f->forall k (s:fs),(forall i,derives K (Eq (nth i (arguments k s) Zero)(rn f(nth i xs Zero))))->derives K (data (rs f p) k s)->derives K (rename_formula f X).
Definition each G p k xs X (M:derives G (tables p))(go:callback G p xs X):branch (step k) G (p 0)(base p k)(Succ(limit p k))(p 1)(Succ(p 0))(invoke Tree xs) X.
Proof.
 unfold branch,raise;pose (f:=fun i=>ar k+i);match goal with |-derives (?F::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block (ar k) G (p 0) F) end.
 eapply (go _ f m k Var);[intro i;eapply (argument _ (step k) _ _ _ _ Tree (arguments k Var) xs i);[reflexivity|apply here]|].
 pose proof (m _ M) as mm;unfold tables in mm;rewrite model_ren in mm.
 destruct k;cbn [data];[apply eq_reflexivity|apply and_intro|apply and_intro;[|apply and_intro;[eapply recover;[exact mm|]|]]].
 - exact (recursive_premise _ (step Sweep)(p 6)(Succ(p 7))(p 1)(Succ(p 0))(invoke Tree xs) 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)).
 - exact (external_premise _ (step Sweep)(p 6)(Succ(p 7))(p 1)(Succ(p 0))(invoke Tree xs) 0 Shift [Var 6;Var 7;Var 8;Var 9;Var 10] ltac:(cbn;lia) eq_refl (here _ _)).
 - exact (recursive_premise _ (step Copy)(p 4)(Succ(p 5))(p 1)(Succ(p 0))(invoke Tree xs) 0 Tree [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Succ(Var 6);Var 7;Var 8] ltac:(cbn;lia) eq_refl (here _ _)).
 - exact (recursive_premise _ (step Copy)(p 4)(Succ(p 5))(p 1)(Succ(p 0))(invoke Tree xs) 1 Substitute [Var 11;Var 12;Var 7;Var 9] ltac:(cbn;lia) eq_refl (here _ _)).
 - exact (external_premise _ (step Copy)(p 4)(Succ(p 5))(p 1)(Succ(p 0))(invoke Tree xs) 0 Context [Var 13;Var 11;Var 7;Var 8;Var 10] ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Theorem invert G p b d w m t l n u a X (M:derives G (tables p))(O:derives G (track p b d w m t l n u a))(go:callback G p [b;d;w;m;t;l;n;u;a] X):derives G X.
Proof.
 pose (xs:=[b;d;w;m;t;l;n;u;a]);pose proof (alternatives G p Tree xs M O) as al.
 assert (rules:derives G (Or (program_at [step Copy](p 0)(p 4)(Succ(p 5))(p 1)(Succ(p 0))(invoke Tree xs))(program_at [step Start;step Sweep](p 0)(p 6)(Succ(p 7))(p 1)(Succ(p 0))(invoke Tree xs)))) by (eapply or_elim;[exact al|apply false_elim;exact (prune _ _ _ no_proxy _ _ _ _ _ _ xs (here _ _))|apply here]).
 eapply or_elim;[exact rules| |].
 - eapply (run [step Copy]);[split;[|exact tt]|apply here].
   eapply (branch_weaken _ G);[intros ? ?;right;assumption|exact (each G p Copy xs X M go)].
 - eapply (run [step Start;step Sweep]);[split;[|split;[|exact tt]]|apply here].
   + eapply (branch_weaken _ G);[intros ? ?;right;assumption|exact (each G p Start xs X M go)].
   + eapply (branch_weaken _ G);[intros ? ?;right;assumption|exact (each G p Sweep xs X M go)].
Qed.
End ArithmeticOccurrenceRouteInversion.
Print Assumptions ArithmeticOccurrenceRouteInversion.invert.
