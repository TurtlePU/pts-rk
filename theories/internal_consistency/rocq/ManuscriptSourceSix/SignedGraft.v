(** A conversion handler with a signed induction result on physical slot one.
    The two table widths are chosen before opening the written signed proof. *)
From PTSrk.SelfConsistency Require Import ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
From ManuscriptSourceSix Require Export PhysicalConversion SignedSteps SignedChildren.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require Import SubjectTags TagPackets Storage.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation pairrow:=CertificateLabels.paired.
Definition source e c l r A:=fact(e 1)(Succ(e 0))Tree[c;ej(e 8)(e 9)l r A].
Definition claim e B cap c l r A:=Imp(source e c l r A)(SignedFamily.family e B cap l r).
Lemma claim_bounded e B cap c l r A:bounded(claim e B cap c l r A).
Proof. apply bounded_imp;[apply fact_bounded|apply SignedFamily.small]. Qed.
Definition ctx (e:nat->term) V T R m n d C:=SignedRows.regs[e 0;e 1;e 2;V;T;R;m;n;d;C].
Definition inputs (n D E p x h A B g cap:term):=[n;D;E;p;x;h;A;B;g;cap].
Definition stored L K V T n D E p x h A B g cap:=BEx cap
 (pairrow(sh L)(sh K)(sh V)(sh T)(sh n)(sh D)(sh E)
  (ConversionInput.code(sh A)(sh B)(sh p)(Var 0))(sh x)(sh h)(sh B)(sh g)).
Lemma pair_ren L K V T n D E c x h A g f:rename_formula f(pairrow L K V T n D E c x h A g)=
 pairrow(rn f L)(rn f K)(rn f V)(rn f T)(rn f n)(rn f D)(rn f E)(rn f c)(rn f x)(rn f h)(rn f A)(rn f g).
Proof. unfold pairrow,CertificateLabels.row,GradeInduction.typed;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma store_small L K V T n D E p x h A B g cap:bounded(stored L K V T n D E p x h A B g cap).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma store_ren L K V T n D E p x h A B g cap f:
 rename_formula f(stored L K V T n D E p x h A B g cap)=stored(rn f L)(rn f K)(rn f V)(rn f T)
 (rn f n)(rn f D)(rn f E)(rn f p)(rn f x)(rn f h)(rn f A)(rn f B)(rn f g)(rn f cap).
Proof. unfold stored,BEx;cbn[rename_formula];rewrite pair_ren.
 unfold ConversionInput.code,TypingProgram.node;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticTypedSourceApplicationRules.codes_rename.
 cbn[map rn lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma seal G L K V T n D E p x h A B g cap q (fit:derives G(Le q cap))
 (P:derives G(pairrow L K V T n D E(ConversionInput.code A B p q)x h B g)):
 derives G(stored L K V T n D E p x h A B g cap).
Proof. apply(ex_intro _ _ q);unfold inst,pairrow,CertificateLabels.row,GradeInduction.typed;cbn[subst_formula];rewrite !fact_subst.
 unfold ConversionInput.code,TypingProgram.node;cbn[map];rewrite ArithmeticTypedVariable.unary_subst;cbn[codes];rewrite !ArithmeticCallSyntax.pair_subst.
 cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;exact(and_intro _ _ _ fit P). Qed.
Lemma labels_ren L K f:rename_formula f(CertificateLabels.model L K)=CertificateLabels.model(rn f L)(rn f K).
Proof. unfold CertificateLabels.model;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma paid_pair G L K V T n D E p x h A B g q l r R m C
 (joint:derives G(TypingProgram.model V R m T))(labels:derives G(CertificateLabels.model L K))
 (prev:derives G(pairrow L K V T n D E p x h A g))
 (left:derives G(SignedRows.er V T n A l))(right:derives G(SignedRows.er V T n B r))(edge:derives G(SignedRows.row V T n q l r))
 (bounds:Workspace.small G(SignedRows.regs(inputs n D E p x h A B g q))C)
 (typed_room:derives G(Le(NumericFormation.width TypingProgram.conversion C)V))(label_room:derives G(Le(Workspace.price C)L)):
 derives G(pairrow L K V T n D E(ConversionInput.code A B p q)x h B g).
Proof.
 pose(a:=SignedRows.regs[A;B;p;q;h]).
 assert(F:Workspace.small G a C)by(intros [|[|[|[|[|i]]]]];first[exact(bounds 6)|exact(bounds 7)|exact(bounds 3)|
 exact(bounds 9)|exact(bounds 5)|destruct i;apply zero]).
 apply and_intro.
 - eapply (ConversionInput.from_entries G V R m T n D E p x A B g q l r);[exact joint|apply and_intro;[exact(and_left _ _ _ prev)|apply and_intro;[exact left|apply and_intro;assumption]]|].
   eapply (NumericFormation.price _ TypingProgram.conversion(SignedRows.regs[n;D;E;A;B;p;q;x;g]) C);[|exact typed_room].
   intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];first[exact(bounds 0)|exact(bounds 1)|exact(bounds 2)|exact(bounds 6)|
   exact(bounds 7)|exact(bounds 3)|exact(bounds 9)|exact(bounds 4)|exact(bounds 8)|destruct i;apply zero].
 - apply(CertificateLabels.install _ _ _ conversion_case a labels).
   + intros i _;eapply transitive;[apply F|eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|exact label_room]].
   + exact(and_intro _ _ _ (and_right _ _ _ prev)(eq_reflexivity _ _)).
   + eapply transitive;[|exact label_room];change(derives G(Le(invoke Tree[ConversionInput.code A B p q;h])(Workspace.price C))).
     rewrite <-(PhysicalConversion.label_address A B p q h);apply Workspace.pay;[vm_compute;lia|exact F].
Qed.
Lemma on_answer G e L K D E p x h A B g cap l r
 (joint:derives G(SignedSteps.service e))(labels:derives G(CertificateLabels.model L K))
 (prev:derives G(pairrow L K(e 3)(e 4)(e 7)D E p x h A g))
 (left:derives G(SignedRows.er(e 3)(e 4)(e 7)A l))(right:derives G(SignedRows.er(e 3)(e 4)(e 7)B r))
 (edge:derives G(answer e cap l r))
 (typed_room:derives G(Le(NumericFormation.width TypingProgram.conversion(codes(inputs(e 7)D E p x h A B g cap)))(e 3)))
 (label_room:derives G(Le(Workspace.price(codes(inputs(e 7)D E p x h A B g cap)))L)):
 derives G(stored L K(e 3)(e 4)(e 7)D E p x h A B g cap).
Proof.
 eapply open_answer;[exact edge|]. intros J f mv q bound row. rewrite store_ren.
 pose(C:=codes(inputs(e 7)D E p x h A B g cap));pose(Bs:=SignedRows.fits G(inputs(e 7)D E p x h A B g cap)).
 pose proof(mv _ joint)as M;rewrite SignedSteps.service_ren in M. pose proof(mv _ labels)as H;rewrite labels_ren in H.
 pose proof(mv _ prev)as P;rewrite pair_ren in P. pose proof(mv _ left)as X;pose proof(mv _ right)as Y;
 unfold SignedRows.er in X,Y;rewrite fact_rename in X,Y.
 pose proof(mv _ typed_room)as tc;pose proof(mv _ label_room)as lc;cbn[rename_formula]in tc,lc;rewrite NumericFormation.width_ren in tc;rewrite price_ren in lc.
 apply(seal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q bound);eapply (paid_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn f C));
 [exact M|exact H|exact P|exact X|exact Y|exact row| |exact tc|exact lc].
 intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];first[exact(mv _ (Bs 0))|exact(mv _ (Bs 1))|exact(mv _ (Bs 2))|exact(mv _ (Bs 3))|
 exact(mv _ (Bs 4))|exact(mv _ (Bs 5))|exact(mv _ (Bs 6))|exact(mv _ (Bs 7))|exact(mv _ (Bs 8))|exact(transitive _ _ _ _ bound(mv _ (Bs 9)))|destruct i;apply zero].
Qed.
Definition registers d C s A B level pc qc x h:=
 SignedRows.regs[tj d C s B;d;C;s;A;B;level;pc;qc;x;h].
Definition sites d C s A B level:=[tj d C s A;ej d C A B(unary TSort level)].
Definition occurrence k cf t h u:=occ(unary TSort k)cf t h u.
Lemma select_formed G e t k cf A h g u
 (formation:derives G(PhysicalConversion.formed(e 0)(e 1)(e 2)(e 8)(e 9)t k cf A h g))
 (erase:derives G(SignedRows.er(e 3)(e 4)(e 7)A u))(scope:derives G(fact(e 5)(e 6)Scope[e 7;u])):
 derives G(selected e t(occurrence k cf A h u)).
Proof. exact(and_intro _ _ _ (and_left _ _ _ formation)(and_intro _ _ _ (and_right _ _ _ (and_right _ _ _ formation))(and_intro _ _ _ erase scope))). Qed.
Theorem conversion G e V T R m L K n d C s X Y level pc qc x h D E p g
 k1 cf1 A h1 l k2 cf2 B h2 r sites_cap cap
 (F:=ctx e V T R m n d C)(reg:=registers d C s X Y level pc qc x h)
 (budget:=codes(inputs n D E p x h A B g cap))
 (raw:derives G(model(e 0)(e 1)(Succ(e 0))))(supplied:derives G(SourceCapPacket.resources e))
 (parent:derives G(Le(SubjectTags.node conversion_case reg)(e 7)))(depth:derives G(Le n(ceiling(e 0))))
 (children:derives G(fact(e 1)(Succ(e 0))Children[codes[pc;qc];codes(sites d C s X Y level)]))
 (signed_child:derives G(claim F sites_cap cap qc X Y(unary TSort level)))
 (typed_child:derives G(PhysicalConversion.point e n pc x h V T L K D E p A g))
 (left:derives G(PhysicalConversion.formed(e 0)(e 1)(e 2)d C X k1 cf1 A h1 g))
 (right:derives G(PhysicalConversion.formed(e 0)(e 1)(e 2)d C Y k2 cf2 B h2 g))
 (left_er:derives G(SignedRows.er V T n A l))(right_er:derives G(SignedRows.er V T n B r))
 (left_scope:derives G(fact R m Scope[n;l]))(right_scope:derives G(fact R m Scope[n;r]))
 (names:fits G sites_cap (occurrence k1 cf1 A h1 l)(occurrence k2 cf2 B h2 r))
 (joint:derives G(TypingProgram.model V R m T))(labels:derives G(CertificateLabels.model L K))
 (typed_room:derives G(Le(NumericFormation.width TypingProgram.conversion budget)V))
 (label_room:derives G(Le(Workspace.price budget)L)):
 derives G(And(PhysicalConversion.formed(e 0)(e 1)(e 2)d C Y k2 cf2 B h2 g)
 (And(SourceCapPacket.joined e n(SubjectTags.node conversion_case reg)x h)(stored L K V T n D E p x h A B g cap))).
Proof.
 pose(edge:=SignedChildren.physical G(e 0)(e 1)[pc;qc](sites d C s X Y level)1 eq_refl ltac:(cbn;lia) raw children).
 pose(all:=imp_elim _ _ _ signed_child edge).
 apply and_intro;[exact right|apply and_intro].
 - exact(PhysicalConversion.parent_tag G e n reg parent supplied depth (and_left _ _ _ typed_child)).
 - apply(on_answer G F L K D E p x h A B g cap l r joint labels (and_right _ _ _ typed_child) left_er right_er);[|exact typed_room|exact label_room].
   eapply (SignedFamily.read G F sites_cap cap X Y (occurrence k1 cf1 A h1 l)(occurrence k2 cf2 B h2 r));[exact all|exact names|eapply select_formed;[exact left|exact left_er|exact left_scope]|
   eapply select_formed;[exact right|exact right_er|exact right_scope]].
Qed.
Print Assumptions claim_bounded.
Print Assumptions store_small.
Print Assumptions conversion.
