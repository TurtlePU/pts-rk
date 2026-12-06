(** Eliminate literal private observer rows and literal cost rows by the same
    bounded-clause argument reader. Only opcodes with the requested head enter. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition source_clause k:=match k with
 | ground=>ObservationProgram.form_ground|arrow=>ObservationProgram.form_arrow
 | empty=>ObservationProgram.domain_nil|cons=>ObservationProgram.domain_cons
 | sort_leaf=>ObservationProgram.sort_rule|var_leaf=>ObservationProgram.var_rule
 | lambda=>ObservationProgram.lam_rule|application=>ObservationProgram.app_rule
 | no_args=>ObservationProgram.args_nil|more_args=>ObservationProgram.args_cons end.
Definition source_head k (v:env) : query:=match k with
 | ground=>(Scope,[atom NZero])|arrow=>(Scope,[pair_term(v 0)(v 1)])
 | empty=>(Context,[atom GEmpty])|cons=>(Context,[pair_term(v 0)(v 1)])
 | sort_leaf=>(Tree,[v 0;v 1;unary TSort(v 0);atom NZero;atom CSort])
 | var_leaf=>(Tree,[v 0;v 1;unary TVar(v 2);v 3;atom CVar])
 | lambda=>(Tree,[v 0;v 1;binary TLam(v 2)(v 3);pair_term(v 4)(v 5);unary CAbstraction(v 6)])
 | application=>(Tree,[v 0;v 1;binary TApp(v 2)(v 3);v 4;pair_term(v 5)(pair_term(v 6)(v 7))])
 | no_args=>(Children,[v 0;v 1;v 2;atom GEmpty;atom GEmpty])
 | more_args=>(Children,[v 0;v 1;v 2;pair_term(v 3)(v 4);pair_term(v 5)(v 6)]) end.
Definition pick (src:bool) :=if src then source_clause else CostProgram.clause.
Definition head_at (src:bool) :=if src then source_head else output.
Definition table (src:bool) :=if src then ObservationProgram.program else CostProgram.program.
Definition op (formation token:bool):=if formation then (if token then Scope else Context) else (if token then Tree else Children).
Definition group (formation token:bool):=if formation then (if token then [ground;arrow] else [empty;cons])
 else (if token then [sort_leaf;var_leaf;lambda;application] else [no_args;more_args]).
Lemma plan_for s b t:plan(op b t)(table s)(map(pick s)(group b t)).
Proof. destruct s,b,t;cbn [op table pick group source_clause CostProgram.program rules ObservationProgram.program
 ObservationProgram.heads map List.app];repeat first[apply done|apply keep|eapply discard;[reflexivity|discriminate|]]. Qed.
Lemma head_exact s b t k (I:In k(group b t)):
 ArithmeticHornProofs.head(body(pick s k))=invoke (op b t)(snd(head_at s k Var)).
Proof. destruct b,t;cbn [group In] in I;repeat destruct I as [<-|I];try contradiction;destruct s;reflexivity. Qed.
Definition premises G V H r:=forall i o xs,nth_error (recursive r) i=Some(invoke o xs)->derives G(fact H(Succ V)o xs).
Lemma inspect G V R m H s b t xs Z
 (M:derives G(ArithmeticPositiveClosureSyntax.least (operator(table s)(shift_term V)(shift_term R)(shift_term m))H(Succ V)))
 (D:derives G(fact H(Succ V)(op b t) xs))
 (use:forall k,In k(group b t)->forall J f,mv G J f->
   (forall i,derives J(Eq(nth i(snd(head_at s k Var))Zero)(rn f(nth i xs Zero))))->
   premises J (rn f V)(rn f H)(pick s k)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply run;[|eapply(prune _ _ _ (plan_for s b t));eapply member_instance;[exact M|exact(and_left _ _ _ D)|exact(and_right _ _ _ D)]].
 assert(each:forall k,In k(group b t)->branch(pick s k) G V R m H(Succ V)(invoke(op b t)xs)Z).
 { intros k I;unfold branch;set(r:=pick s k);set(n:=ArithmeticClauseFormula.local_count(body r)).
   pose proof(here (ArithmeticBoundedQuantifierBlocks.context n V G)(matrix r R m H(Succ V)(invoke(op b t)xs))) as P.
   apply(use k I _ (fun i=>n+i)).
   - intros A Q;apply under,ArithmeticBoundedQuantifierBlocks.push,Q.
   - intro i;exact(argument _ r R m H(Succ V)(op b t)_ xs i (head_exact s b t k I) P).
   - intros i o ys E;change (nth_error(recursive r)i=Some(invoke o ys)) in E;eapply(recursive_premise _ r R m H(Succ V)_ i o ys);[| |exact P].
     + apply nth_error_Some;rewrite E;discriminate.
     + exact(nth_error_nth _ _ Zero E). }
 assert (collect:forall ks,(forall k,In k ks->branch(pick s k) G V R m H(Succ V)(invoke(op b t)xs)Z)->
   branches(map(pick s)ks) G V R m H(Succ V)(invoke(op b t)xs)Z).
 { induction ks as [|k ks IH];intro take;[exact tt|split;[apply take;left;reflexivity|apply IH;intros j L;apply take;right;exact L]]. }
 exact(collect _ each).
Qed.
Ltac cases_in I := cbn [group In] in I;repeat destruct I as [<-|I];try contradiction.
Local Abbreviation sh:=shift_term.
Fixpoint with_fields (xs:list term) (e:env):env:=match xs with []=>e|x::tail=>BoundedWalk.bind x(with_fields tail e) end.
Lemma fields_app xs ys e i:with_fields(xs++ys)e i=with_fields xs(with_fields ys e)i.
Proof. revert i;induction xs;intros [|i];cbn [List.app with_fields BoundedWalk.bind];auto. Qed.
Lemma change_one xs x y e G A (E:derives G(Eq x y))
 (D:derives G(subst_formula(with_fields xs(BoundedWalk.bind x e))A)):derives G(subst_formula(with_fields xs(BoundedWalk.bind y e))A).
Proof.
 pose (w:=with_fields(map sh xs)(BoundedWalk.bind(Var 0)(act S e))).
 assert (point:forall z,inst z(subst_formula w A)=subst_formula(with_fields xs(BoundedWalk.bind z e)) A).
 { intro z;unfold inst;rewrite ArithmeticSubstitutionComposition.formula_comp;apply ArithmeticFormulaSubstitution.subst_formula_ext.
   unfold w;clear -e z;induction xs as [|s ss IH];intros [|i];cbn [with_fields map BoundedWalk.bind act];
   first[reflexivity|apply ArithmeticEquality.instantiate_shift_term|apply IH]. }
 pose proof(eq_subst G x y(subst_formula w A)) as T;rewrite !point in T;exact(T E D).
Qed.
Lemma field_transport G xs ys (E:ArithmeticFactTransport.fields G xs ys):
 forall prefix A e,derives G(subst_formula(with_fields prefix(with_fields xs e)) A)->
 derives G(subst_formula(with_fields prefix(with_fields ys e)) A).
Proof.
 revert ys E;induction xs as [|x xs IH];intros [|y ys] E prefix A e D;try contradiction;[exact D|].
 pose proof(change_one prefix x y (with_fields xs e) G A (fst E) D) as T.
 assert (shift_prefix:forall zs,subst_formula(with_fields(prefix++[y])(with_fields zs e)) A=
 subst_formula(with_fields prefix(with_fields(y::zs)e)) A).
 { intro zs;apply ArithmeticFormulaSubstitution.subst_formula_ext;intro i;exact(fields_app prefix [y] (with_fields zs e) i). }
 rewrite <-shift_prefix;apply(IH ys (snd E));rewrite shift_prefix;exact T.
Qed.
Lemma fields_ren xs e f A:rename_formula f(subst_formula(with_fields xs e) A)=
 subst_formula(with_fields(map(rn f)xs)(act f e)) A.
Proof. rewrite ArithmeticFormulaActions.rename_subst_formula;apply ArithmeticFormulaSubstitution.subst_formula_ext;
 induction xs;intros [|i];cbn [with_fields map BoundedWalk.bind act];auto. Qed.
Lemma aligned G xs ys (L:length xs=length ys) (F:forall i,derives G(Eq(nth i xs Zero)(nth i ys Zero))):
 ArithmeticFactTransport.fields G xs ys.
Proof. revert ys L F;induction xs;intros [|y ys] L F;try discriminate;[exact tt|split;[exact(F 0)|]].
 apply IHxs;[cbn in L;lia|intro i;exact(F(S i))]. Qed.
Definition count s b := if b:bool then (if s:bool then 1 else 2) else (if s then 5 else 4).
Lemma analyze G V R m H s b t xs A e
 (M:derives G(ArithmeticPositiveClosureSyntax.least (operator(table s)(shift_term V)(shift_term R)(shift_term m))H(Succ V)))
 (D:derives G(fact H(Succ V)(op b t)xs)) (L:length xs=count s b)
 (use:forall k,In k(group b t)->forall J f,mv G J f->premises J(rn f V)(rn f H)(pick s k)->
   derives J(fact(rn f H)(Succ(rn f V))(op b t)(snd(head_at s k Var)))->
   derives J(subst_formula(with_fields(snd(head_at s k Var))(act f e))A)):
 derives G(subst_formula(with_fields xs e)A).
Proof.
 eapply(inspect _ _ _ _ _ _ _ _ _ _ M D);intros k I J f move F C;rewrite fields_ren.
 assert (E:ArithmeticFactTransport.fields J (snd(head_at s k Var)) (map(rn f)xs)).
 { apply aligned.
 - rewrite length_map,L;destruct b,t;cases_in I;destruct s;reflexivity.
 - intro i;rewrite ArithmeticArgumentPruning.nth_rename;apply F. }
 apply(field_transport _ _ _ E [] A _);apply(use k I J f move C).
 eapply ArithmeticFactTransport.transport;[apply aligned;[rewrite length_map,L;destruct b,t;cases_in I;destruct s;reflexivity|
 intro i;rewrite ArithmeticArgumentPruning.nth_rename;apply ArithmeticEquality.symmetry,F]|].
 pose proof(move _ D) as T;rewrite fact_rename in T;exact T.
Qed.
