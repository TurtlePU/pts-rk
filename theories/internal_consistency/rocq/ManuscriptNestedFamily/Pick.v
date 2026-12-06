(** Recover the private keys from the two measured packs after selecting the
    context from the original argument equality. *)
From Stdlib Require Import List Lia.
From ManuscriptNestedFamily Require Source.
From ManuscriptShiftInduction Require Emit.
From ManuscriptMeasuredCongruence Require Input Rows.
From ManuscriptMeasuredRules Require Ports.
From ManuscriptFormationGraph Require Application ProductRows MeasuredRow RuleGraph Children CutCredit.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationOperator Require Reserve Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticFactTransport ArithmeticCallBounds
 ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticModelCarrier ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Definition answer (e:env):=Reserve.typed(e 19)(e 3)(e 4)(e 9)(e 18).
Definition output out a p q:=Reserve.typed out(a 0)(a 1)(a 10)(Input.root a p q).
Lemma output_ren out a p q f:rename_formula f(output out a p q)=output(rn f out)(act f a)(rn f p)(rn f q).
Proof. unfold output,Input.root;rewrite Reserve.moved,Emit.digit_ren;reflexivity. Qed.
Definition layout W R H (a w:env) u k c h s p q out i:=
 nth i[W;R;H;a 0;a 1;a 2;a 4;a 8;a 5;a 10;w 0;w 3;w 5;u;k;c;h;s;Input.root a p q;out;p;q;a 9]Zero.
Definition params W R H (a:env) p:=Application.env_for W R W H(a 0)(a 1)(a 4)(a 5)p.
Definition label (a w:env):=tj(w 0)(binary GExtend(a 1)(a 4))(a 5)(U(w 3)).
Lemma label_ren a w f:rn f(label a w)=label(act f a)(act f w).
Proof. unfold label;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition use:=forall G e,Source.data G e->derives G(answer e).
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)| let r:=constr:(and_right _ _ _ h)in pull r].
Local Ltac open_guards gd:=unfold Rows.src,RuleGraph.guard in gd;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application_equality make
 ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in gd;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in gd;cbn [map subst_term]in gd.
Section Extract.
Context {G W R lo out a w p q P H}(D:Input.data G W R lo out a p q)
 (raw:derives G(model lo P(Succ lo)))(dim:derives G(Depth.model lo H))
 (parts:derives G(ProductRows.data(params lo P H a p)w)).
Theorem selected u k h s (arg:derives G(rr lo P Tree[u;tj(a 0)(a 1)(a 8)(a 4)]))
 (arg_ht:derives G(Depth.tree lo H u k))(kf:le G k q)
 (fam_ht:derives G(Depth.tree lo H(w 7)h))(hf:le G h p)
 (seed:derives G(rr lo P Tree[s;cj(a 0)(a 1)]))(sf:le G s q):
 Source.data G(layout lo P H a w u k(w 7)h s p q out).
Proof.
 pose(fund:=Input.ticket D);pose(wl:=and_left _ _ _ fund).
 pose proof(Carriers.guards _ _ _ _ _ _ _ (Input.raw D)raw wl(Input.guard D))as guard.
 pose(literal:=and_left _ _ _(Ports.child G W R lo out RuleGraph.application_eq a[p;q]1 eq_refl ltac:(cbn;lia)fund)).
 pose(eqarg:=ArithmeticModelCarrier.original_fact G W lo R P Tree[q;ej(a 0)(a 1)(a 8)(a 9)(a 4)]wl(Input.raw D)raw literal).
 pose(cut:=Rows.old_cut _ _ _ _ guard);pose(sc:=Rows.scope_arg _ _ _ _ false guard).
 clearbody cut sc. open_guards guard. unfold ProductRows.data in parts;cbn[ArithmeticClauseInvariant.formulas]in parts.
 assert(N:derives G(rr lo P Natural[a 0;a 2]))by(pull guard).
 assert(Dn:derives G(rr lo P Natural[a 0;w 1]))by(pull parts).
 assert(DS:derives G(rr lo P Natural[w 0;Succ(w 1)]))by(pull parts).
 pose(same:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ raw Dn N).
 pose(next:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)(ArithmeticEquality.successor _ _ _ same)DS).
 constructor;cbn [layout nth];first[assumption|pull parts|pull guard|
 exact(Source.payment G a p q q k h (reflexive _ _)kf hf)|
 exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(Input.tree D))wl)|
 exact(and_left _ _ _(and_right _ _ _ fund))].
Qed.
End Extract.
Section Extract.
Context {G W R lo out a w p q P H}(D:Input.data G W R lo out a p q)
 (raw:derives G(model lo P(Succ lo)))(dim:derives G(Depth.model lo H))
 (parts:derives G(ProductRows.data(params lo P H a p)w)).
Definition argpack:=MeasuredRow.pack lo P lo H(tj(a 0)(a 1)(a 8)(a 4))q.
Theorem with_seed (consumer:use)(s:term)(seed:derives G(rr lo P Tree[s;cj(a 0)(a 1)]))
 (sf:le G s q)(operand:derives G argpack):derives G(output out a p q).
Proof.
 assert(below:derives G(DepthView.below lo H(w 7)p)).
 { unfold ProductRows.data in parts;cbn [ArithmeticClauseInvariant.formulas]in parts;pull parts. }
 eapply(Children.open_below _ _ _ _ _ _ below);intros J f h m edge body;rewrite output_ren.
 pose proof(m _ operand)as op;unfold argpack in op;rewrite MeasuredRow.ren,ArithmeticTypedSourceTreeViews.tj_rename in op.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ op);intros K g u k mv0 typed ht fit;rewrite output_ren.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename in typed.
 pose(site:=Input.move _ _ _ _ _ _ _ _ _ _ mv0(Input.move _ _ _ _ _ _ _ _ _ _ m D)).
 pose proof(mv0 _ (m _ raw))as M;rewrite !model_rename in M.
 pose proof(mv0 _ (m _ dim))as N;rewrite !Depth.model_ren in N.
 pose proof(mv0 _ (m _ parts))as F;rewrite !Application.data_ren in F.
 pose proof(mv0 _ body)as B;unfold Depth.tree in B;rewrite DepthView.row_ren in B.
 pose proof(mv0 _ (m _ seed))as C;rewrite !fact_rename in C;cbn [map]in C;
 unfold cj in C;rewrite !ArithmeticArgumentPruning.unary_rename,!ArithmeticCallSyntax.pair_rename in C.
 exact(consumer K _ (selected site M N F u k(rn g h)(rn g(rn f s))typed ht fit B
   (ArithmeticCallBounds.forget_successor _ _ _(mv0 _ edge))C(mv0 _ (m _ sf)))).
Qed.
End Extract.
