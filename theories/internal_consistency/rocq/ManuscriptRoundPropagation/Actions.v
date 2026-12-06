(** Local obligations only refer to a single actual positive-degree pass in
    its original service. They do not quantify over a tape or a run. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticOrderDeductions ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder.
From ManuscriptArithmeticPass Require DegreeProgram PassRows Workspace RawViews.
From ManuscriptFixedPass Require Allocation.
From ManuscriptArithmeticTyping Require GradeInduction TypingProgram.
From ManuscriptPassLabels Require CertificateLabels ZeroPass.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptRoundPropagation Require Export Payload ZeroDegree.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition pair (p b:env) q s h:=CertificateLabels.paired(b 4)(b 5)(b 2)(b 3)(p 0)(p 1)(p 2)q s h(p 3)(p 4).
Definition pair_template:=pair(tailvars 11)(tailvars 3)(Var 0)(Var 1)(Var 2).
Definition output (p b:env) s h:=locals 1(b 2)pair_template([s;h]++front 8 b)p.
Lemma pair_sub p b q s h f:subst_formula f(pair p b q s h)=pair(mapped(st f)p)(mapped(st f)b)(st f q)(st f s)(st f h).
Proof. unfold pair,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma pair_exact p b q s h:RoundLogic.call pair_template([q;s;h]++front 8 b)p=pair p b q s h.
Proof. unfold RoundLogic.call,pair_template;rewrite pair_sub;reflexivity. Qed.
Lemma put G p b q s h (P:derives G(pair p b q s h)):derives G(output p b s h).
Proof. apply(introduce _ 1 _ pair_template _ p (fun _=>q));[intros;exact(Workspace.field _ _ _ _ _ 3 (and_left _ _ _ P))|].
 change(derives G(RoundLogic.call pair_template([q;s;h]++front 8 b)p));rewrite pair_exact;exact P. Qed.
Definition open_output G p b s h Z (P:derives G(output p b s h))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall q,derives J(pair(mapped(rn f)p)(mapped(rn f)b)q(rn f s)(rn f h))->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply(eliminate _ 1 _ pair_template _ p _ P);intros J f m a B H;rewrite map_app,front_map in H.
 change (derives J(RoundLogic.call pair_template([a 0;rn f s;rn f h]++front 8(mapped(rn f)b))(mapped(rn f)p))) in H.
 rewrite pair_exact in H;exact(use _ _ m _ H). Qed.
Lemma shift_peak G p b q s h j k (E:derives G(Eq j k))(P:derives G(Bank.evidence p b q s h j)):derives G(Bank.evidence p b q s h k).
Proof. apply and_intro;[exact(and_left _ _ _ P)|].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [s;h;p 5;j]);[repeat split;first[apply eq_reflexivity|exact E|exact tt]|exact(and_right _ _ _ P)].
Qed.
Lemma wires G p b q s h x y k (S:derives G(Eq s x))(H:derives G(Eq h y))(P:derives G(Bank.evidence p b q s h k)):
 derives G(Bank.evidence p b q x y k).
Proof. apply and_intro;[apply and_intro|].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [p 0;p 1;p 2;q;s;p 3;p 4]);[repeat split;first[apply eq_reflexivity|exact S|exact tt]|exact(and_left _ _ _ (and_left _ _ _ P))].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [q;h]);[repeat split;first[apply eq_reflexivity|exact H|exact tt]|exact(and_right _ _ _ (and_left _ _ _ P))].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [s;h;p 5;k]);[repeat split;first[apply eq_reflexivity|exact S|exact H|exact tt]|exact(and_right _ _ _ P)].
Qed.
Lemma degree G V H d d' s h x y c (E:derives G(Eq d d'))(P:derives G(DegreeProgram.pass V H d s h x y c)):
 derives G(DegreeProgram.pass V H d' s h x y c).
Proof. eapply(ArithmeticFactTransport.transport _ _ _ _ [d;s;h;x;y;c]);[repeat split;first[apply eq_reflexivity|exact E|exact tt]|exact P]. Qed.
Definition fixed (v:term)(b:env):=And(Eq(b 0)(Room.raw v))(And(Eq(b 2)(Room.six v))(And(Eq(b 4)(Room.marks v))(Eq(b 6)(Room.marks v)))).
Definition local p v b H q k s h x y c:=And(fixed v b)(And(Bank.models b)
 (And(DegreeProgram.table(b 0)(b 0)(b 1)H)(And(DegreeProgram.pass(b 0)H(Succ k)s h x y c)
 (And(Le(Succ k)(p 5))(Bank.evidence p b q s h(Succ k)))))).
Record prior G p v q k s h x y c := {
 earlier : env; earlier_models : derives G(Bank.models earlier); earlier_widths : derives G(fits earlier v);
 earlier_evidence : derives G(Bank.evidence p earlier q s h(Succ k));
 physical_width:term; physical_raw:term; physical_service:term; physical_table:term;
 covered:derives G(Le physical_width v); original:derives G(RawViews.old physical_width physical_raw);
 subject_scope:derives G(RawViews.sc physical_width physical_raw(p 0)s);
 label_scope:derives G(RawViews.sc physical_width physical_raw(p 0)h);
 written:derives G(RoundTransition.actual physical_width(p 0)(Succ k)s h physical_service physical_table x y c)
}.
Arguments earlier {_ _ _ _ _ _ _ _ _ _}.
Lemma models_ren b f:rename_formula f(Bank.models b)=Bank.models(mapped(rn f)b).
Proof. unfold Bank.models,TypingProgram.model,CertificateLabels.model,DegreeCaps.table;cbn [rename_formula];rewrite Allocation.old_ren,
 !ArithmeticPositiveClosureSyntax.least_rename,!ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma evidence_ren p b q s h k f:rename_formula f(Bank.evidence p b q s h k)=Bank.evidence(mapped(rn f)p)(mapped(rn f)b)(rn f q)(rn f s)(rn f h)(rn f k).
Proof. unfold Bank.evidence,CertificateLabels.paired,CertificateLabels.row,GradeInduction.typed,DegreeCaps.cap;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition lift_prior G J f p v q k s h x y c (m:ArithmeticSourceModelWitnesses.extends G J f)(P:prior G p v q k s h x y c):
 prior J(mapped(rn f)p)(rn f v)(rn f q)(rn f k)(rn f s)(rn f h)(rn f x)(rn f y)(rn f c).
Proof.
 destruct P as [b bm bw be w R S H W M X Y D].
 refine(Build_prior _ _ _ _ _ _ _ _ _ _ (mapped(rn f)b) _ (m _ bw) _ (rn f w)(rn f R)(rn f S)(rn f H)(m _ W) _ _ _ _).
 - pose proof(m _ bm)as a;rewrite models_ren in a;exact a.
 - pose proof(m _ be)as a;rewrite evidence_ren in a;exact a.
 - pose proof(m _ M)as a;rewrite Allocation.old_ren in a;exact a.
 - pose proof(m _ X)as a;rewrite RawViews.sc_ren in a;exact a.
 - pose proof(m _ Y)as a;rewrite RawViews.sc_ren in a;exact a.
 - pose proof(m _ D)as a;rewrite RoundTransition.actual_ren in a;exact a.
Qed.
Definition preserve_positive:=forall G p v b H q k s h x y c,prior G p v q k s h x y c->
 derives G(local p v b H q k s h x y c)->derives G(Le(Succ Zero)c)->derives G(output p b x y).
Definition lower_peak:=forall G p v b H q q' k s h x y c,prior G p v q k s h x y c->
 derives G(local p v b H q k s h x y c)->derives G(pair p b q' x y)->derives G(DegreeCaps.cap(b 6)(b 7)x y(p 5)k).
Theorem typed_output (preserve:preserve_positive) G p v b H q k s h x y c (P:prior G p v q k s h x y c)
 (L:derives G(local p v b H q k s h x y c)):derives G(output p b x y).
Proof.
 pose(svc:=and_right _ _ _ (and_right _ _ _ L)). pose(R:=and_right _ _ _ svc).
 pose(ev:=and_right _ _ _ (and_right _ _ _ R)).
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete _ Zero c (zero _ _))| |].
 - apply(put _ _ _ q). eapply ZeroPass.paired;[apply under;exact(and_left _ _ _ svc)|apply under;exact(and_left _ _ _ R)|
   apply symmetry,here|apply under;exact(and_left _ _ _ ev)].
 - assert(promote:forall A,derives G A->derives (Le(Succ Zero)c::G) A)by(intros;apply under;assumption).
   destruct P as [b0 bm bw be w R0 S H0 W M X Y D]. eapply preserve;[|apply under;exact L|apply here].
   exact(Build_prior _ _ _ _ _ _ _ _ _ _ b0(promote _ bm)(promote _ bw)(promote _ be) w R0 S H0(promote _ W)(promote _ M)(promote _ X)(promote _ Y)(promote _ D)).
Qed.
Lemma local_ren p v b H q k s h x y c f:rename_formula f(local p v b H q k s h x y c)=
 local(mapped(rn f)p)(rn f v)(mapped(rn f)b)(rn f H)(rn f q)(rn f k)(rn f s)(rn f h)(rn f x)(rn f y)(rn f c).
Proof. unfold local,fixed,DegreeProgram.pass;cbn [rename_formula];rewrite models_ren,PassRows.table_ren,fact_rename,evidence_ren.
 unfold Room.raw,Room.six,Room.marks;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition consequence p b x y k:=And(output p b x y)(DegreeCaps.cap(b 6)(b 7)x y(p 5)k).
Theorem positive (hold:preserve_positive)(lower:lower_peak) G p v b H q k s h x y c (P:prior G p v q k s h x y c)
 (L:derives G(local p v b H q k s h x y c)):derives G(consequence p b x y k).
Proof.
 pose(Q:=typed_output hold _ _ _ _ _ _ _ _ _ _ _ _ P L);apply and_intro;[exact Q|].
 eapply(open_output _ _ _ _ _ _ Q);intros J f m q' paired;unfold DegreeCaps.cap;rewrite fact_rename.
 pose proof(m _ L)as l;rewrite local_ren in l.
 exact(lower _ _ _ _ _ _ _ _ _ _ _ _ _ (lift_prior _ _ _ _ _ _ _ _ _ _ _ _ m P) l paired).
Qed.
