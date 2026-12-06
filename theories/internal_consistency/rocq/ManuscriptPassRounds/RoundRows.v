(** A tape digit is the six-field tuple of service width, service model,
    subject, labels, incoming pass model and incoming count. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedDigits
 ArithmeticTreeCodes ArithmeticStructuralCallBounds ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticSourceModelWitnesses ArithmeticFiniteSetActions ArithmeticSubstitutionComposition ArithmeticDomainSyntax.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptFixedPass Require Import Allocation Resources.
From ManuscriptPassRounds Require Export RoundChain RoundSlot RoundTransition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Opaque Resources.service Resources.store old table.
Definition pool (e:env):=Add(e 10)(e 4).
Definition record_code (a:env):=tuple_term(front 6 a).
Definition max_code e:=record_code(fun _=>pool e).
Lemma record_sub a f:st f(record_code a)=record_code(mapped(st f)a).
Proof. unfold record_code;rewrite ArithmeticCallSyntax.tuple_subst;reflexivity. Qed.
Lemma record_ren a f:rn f(record_code a)=record_code(mapped(rn f)a).
Proof. unfold record_code;rewrite ArithmeticCallSyntax.tuple_rename;reflexivity. Qed.
Lemma record_bound G a e (H:forall j,j<6->derives G(Le(a j)(pool e))):derives G(Le(record_code a)(max_code e)).
Proof. unfold max_code,record_code;cbn [front seq map tuple_term].
 do 6 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply H;lia|]);apply reflexive.
Qed.
Definition frame (e:env):=And(valid e)(And(Le(index e(e 0))(e 9))
 (And(Le(Add(e 8)(e 0))(Succ(e 3)))(Eq(e 1)(max_code e)))).
Lemma frame_sub e f:subst_formula f(frame e)=frame(mapped(st f)e).
Proof. unfold frame,max_code;cbn [subst_formula];rewrite valid_sub,index_sub,record_sub;reflexivity. Qed.
Definition source (e a:env):=And(old(a 0)(a 1))(And(sc(a 0)(a 1)(e 5)(a 2))(sc(a 0)(a 1)(e 5)(a 3))).
Lemma source_sub e a f:subst_formula f(source e a)=source(mapped(st f)e)(mapped(st f)a).
Proof. unfold source,sc;cbn [subst_formula];rewrite old_sub,!fact_subst;reflexivity. Qed.
Definition live_fields e i x a:=And(Eq x(record_code a))(And(source e a)(And(Le(e 3)(a 0))
 (And(selected e i(a 6))(Le(a 0)(a 6))))).
Definition live_template:=live_fields(tailvars 9)(Var 7)(Var 8) Var.
Definition live e i x:=locals 7(pool e)live_template[i;x]e.
Definition live_code:=live(tailvars 2)(Var 0)(Var 1).
Lemma live_sub e i x a f:subst_formula f(live_fields e i x a)=live_fields(mapped(st f)e)(st f i)(st f x)(mapped(st f)a).
Proof. unfold live_fields;cbn [subst_formula];rewrite record_sub,source_sub,selected_sub;reflexivity. Qed.
Lemma live_exact e i x a:RoundLogic.call live_template(front 7 a++[i;x])e=live_fields e i x a.
Proof. unfold RoundLogic.call,live_template;rewrite live_sub;reflexivity. Qed.
Lemma live_call e i x:RoundLogic.call live_code[i;x]e=live e i x.
Proof. unfold RoundLogic.call,live_code,live;rewrite locals_sub;reflexivity. Qed.
Lemma put_live G e i x a (B:forall j,j<7->derives G(Le(a j)(pool e)))(P:derives G(live_fields e i x a)):derives G(live e i x).
Proof. apply(introduce _ 7 _ live_template [i;x] e a B);rewrite live_exact;exact P. Qed.
Definition read_live G e i x Z (H:derives G(live e i x))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,(forall j,j<7->derives J(Le(a j)(pool(mapped(rn f)e))))->
 derives J(live_fields(mapped(rn f)e)(rn f i)(rn f x)a)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ 7 _ live_template [i;x] e _ H);intros J f m a B P;cbn [map] in P;rewrite live_exact in P;exact(go _ _ m _ B P). Qed.
Definition offset (k:nat)(a:env)i:=a(k+i).
Definition edge_fields e i x y a:=let b:=offset 6 a in let r:=a 12 in
 And(Eq x(record_code a))(And(Eq y(record_code b))(And(Eq(e 0)(Add(Succ i)r))
 (And(Eq(b 0)(Resources.service(a 0)))(And(source e a)
 (RoundTransition.actual(a 0)(e 5)(Add(e 8)r)(a 2)(a 3)(b 1)(b 4)(b 2)(b 3)(b 5)))))).
Definition edge_template:=edge_fields(tailvars 16)(Var 13)(Var 14)(Var 15) Var.
Definition edge e i x y:=locals 13(pool e)edge_template[i;x;y]e.
Definition edge_code:=edge(tailvars 3)(Var 0)(Var 1)(Var 2).
Lemma edge_sub e i x y a f:subst_formula f(edge_fields e i x y a)=edge_fields(mapped(st f)e)(st f i)(st f x)(st f y)(mapped(st f)a).
Proof. unfold edge_fields;cbn [subst_formula];rewrite !record_sub,source_sub,RoundTransition.actual_sub,(service_sub (a 0) f);reflexivity. Qed.
Lemma edge_exact e i x y a:RoundLogic.call edge_template(front 13 a++[i;x;y])e=edge_fields e i x y a.
Proof. unfold RoundLogic.call,edge_template;rewrite edge_sub;reflexivity. Qed.
Lemma edge_call e i x y:RoundLogic.call edge_code[i;x;y]e=edge e i x y.
Proof. unfold RoundLogic.call,edge_code,edge;rewrite locals_sub;reflexivity. Qed.
Lemma put_edge G e i x y a (B:forall j,j<13->derives G(Le(a j)(pool e)))(P:derives G(edge_fields e i x y a)):derives G(edge e i x y).
Proof. apply(introduce _ 13 _ edge_template [i;x;y] e a B);rewrite edge_exact;exact P. Qed.
Local Transparent old table.
Lemma measured_source e a:bounded(source e a).
Proof. apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma live_small:bounded live_code.
Proof. apply locals_bounded;unfold live_template,live_fields;apply bounded_and;[constructor|apply bounded_and;[apply measured_source|]].
 apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|constructor]].
Qed.
Lemma edge_small:bounded edge_code.
Proof. apply locals_bounded;unfold edge_template,edge_fields.
 do 4 (apply bounded_and;[constructor|]). apply bounded_and;[apply measured_source|].
 unfold RoundTransition.actual,installed. apply bounded_and;[apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|
 apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded]|].
 apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|constructor]]].
Qed.
