(** A fixed destination for the arbitrary-cutoff application square. Each
    of its three readbacks may come from an independent pair of checker
    tables. No hereditary or environment tables are needed for them. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticNormalizedFacts ArithmeticTypedSourcePackets ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationSquare ArithmeticNeutralClassifierReadback ArithmeticReadbackCommonChain ArithmeticElementarySubstitutionReadbackSyntax
 ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds ArithmeticNeutralInterchangeSquare ArithmeticSourceModelWitnesses
 ArithmeticNeutralSquarePrice ArithmeticNeutralSquareHeights ArithmeticCountedSquareHeight ArithmeticElementaryForwardCapacity ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticSubstitutionSquareCapacity ArithmeticFusedZeroBinderPrice ArithmeticConstructedStandardReadbackSyntax ArithmeticNeutralSquarePackages.
Module ArithmeticFusedPathDeclarationSquarePrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation res Z:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Z)(syntax_table Z)(normal_bound Z)(normal_table Z)).
Local Abbreviation raw W R op xs:=(fact R(Succ W)op xs). Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation plan:=ArithmeticFusedPathDeclarationSquare.plan. Local Abbreviation cap:=ArithmeticFusedPathDeclarationSquare.capacity.
Local Abbreviation diagram:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation out:=ArithmeticSubstitutionInterchangeModelBounds.output.
Local Abbreviation base P:=(ArithmeticReadbackCommonChain.limit(syntax_bound P)(normal_bound P)).
Local Abbreviation sq:=ArithmeticSubstitutionSquareCapacity.limit. Local Abbreviation pack:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound. Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac grow_base h:=eapply transitive;[exact h|apply increasing].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate out ArithmeticSubstitutionSquareCapacity.limit ArithmeticReadbackCommonChain.limit.
Definition bounds P v:=And(Le(syntax_bound P)v)(Le(normal_bound P)v).
Lemma bounds_ren P v f:rename_formula f(bounds P v)=bounds(rename_parameters f P)(rn f v).
Proof. reflexivity. Qed.
Definition radius v Z:=And(Le(iterate 3413 v)(syntax_bound Z))(Le(iterate 3413 v)(normal_bound Z)).
Lemma radius_ren v Z f:rename_formula f(radius v Z)=radius(rn f v)(rename_parameters f Z).
Proof. unfold radius;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Definition plan_price G B A C W V (ww:derives G(Le W V))(b:derives G(bounds B V))(a:derives G(bounds A V))(c:derives G(bounds C V)):
 derives G(Le(plan B A C W)(iterate 2263 V)).
Proof.
 pose(src:=Add(base B)(base A)).
 pose(ch:=fun P=>ArithmeticSourceSubstitutionReadbackPrice.base_bound G P V).
 assert(s:derives G(Le src(iterate 82 V)))by(rewrite(iterate_add 2 80);apply sum_bound;[exact(ch B(and_left _ _ _ b)(and_right _ _ _ b))|exact(ch A(and_left _ _ _ a)(and_right _ _ _ a))]).
 pose(square:=ArithmeticCountedSquareHeight.compose _ _ _ _ 471 82 (ArithmeticCountedSquareHeight.square G src)s).
 pose(target:=Add(sq src)(Add(base C)W)).
 assert(t:derives G(Le target(iterate 555 V))).
 {rewrite(iterate_add 2 553);apply sum_bound;[exact square|]. eapply transitive with(t:=iterate 82 V);[rewrite(iterate_add 2 80);apply sum_bound;[exact(ch C(and_left _ _ _ c)(and_right _ _ _ c))|grow_base ww]|apply height_monotone;lia]. }
 change(derives G(Le(ArithmeticElementaryForwardCapacity.limit(Add target(normal_bound C)))(iterate 2263 V))).
 unfold ArithmeticElementaryForwardCapacity.limit;rewrite ArithmeticNeutralSquareHeights.forward,(iterate_add 1706 557);apply monotone.
 rewrite(iterate_add 2 555);apply sum_bound;[exact t|grow_base(and_right _ _ _ c)].
Qed.
Definition room G v Z B A C (fund:derives G(radius v Z))(b:derives G(bounds B(iterate 1150 v)))(a:derives G(bounds A(iterate 1150 v)))(c:derives G(bounds C(iterate 1150 v))):
 derives G(cap Z B A C(iterate 256 v)).
Proof.
 assert(w:derives G(Le(out(iterate 256 v))(iterate 1150 v))).
 {eapply transitive with(t:=iterate(249+256)v);[rewrite iterate_add;apply(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSubstitutionInterchangeModelBounds.output_subst ArithmeticNeutralSquareHeights.interchange);apply reflexive|apply height_monotone;lia]. }
 pose(cost:=plan_price G B A C _ _ w b a c);rewrite <-(iterate_add 2263 1150)in cost.
 apply and_intro;apply(transitive _ _ _ _ cost);field fund.
Qed.
Definition input P n t h z:=ArithmeticReadbackCommonChain.input(syntax_bound P)(normal_bound P)(syntax_table P)(normal_table P)n t h z.
Lemma input_ren P n t h z f:rename_formula f(input P n t h z)=input(rename_parameters f P)(rn f n)(rn f t)(rn f h)(rn f z).
Proof. unfold input;rewrite ArithmeticReadbackCommonChain.input_rename;reflexivity. Qed.
Definition commute G Z PB PA PC W R n br nb hb ar na ha total z hz (mz:derives G(conditions Z))(mt:derives G(orig W R))(raw0:derives G(raw W R Substitute[Zero;ar;br;total]))
 (b:derives G(input PB(Succ n)br hb nb))(a:derives G(input PA n ar ha na))(c:derives G(input PC n total hz z))
 (fund:derives G(And(Le(plan PB PA PC W)(syntax_bound Z))(Le(plan PB PA PC W)(normal_bound Z)))):derives G(res Z n na nb z).
Proof.
 pose(p:=ArithmeticFusedPathDeclarationSquare.slots PB PA PC W R Z n br nb hb ar na ha total z hz).
 eapply(ArithmeticNeutralClassifierReadback.square G p).
 unfold ArithmeticElementarySubstitutionReadbackSyntax.inputs,ArithmeticElementarySubstitutionReadbackSyntax.destination.
 repeat first [exact b|exact a|exact c|exact mt|exact raw0|exact(original_model _ _ mz)|exact(normal_model _ _ mz)|solve[field fund]|apply and_intro].
Qed.
Definition square G Z PB PA PC W R n k u a B x ar br ur total nb hb na ha z hz (mz:derives G(conditions Z))(data:derives G(diagram W R n k u a B x ar br ur total))
 (rb:derives G(input PB(Succ n)br hb nb))(ra:derives G(input PA n ar ha na))(rc:derives G(input PC n total hz z))(fund:derives G(cap Z PB PA PC W)):
 derives G(res Z n na nb z).
Proof.
 pose(inter:=ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B x total br ar
 ltac:(field data)(zero G k)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)).
 eapply ex_elim;[exact inter|].
 match goal with |-derives (?P::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G P);pose(info:=and_right _ _ _ (here K P))end.
 pose(q:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total)info).
 unfold shift_formula;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 eapply (commute _ (rename_parameters S Z)(rename_parameters S PB)(rename_parameters S PA)(rename_parameters S PC)_ _ _ _ _ _ _ _ _ _ _ _);
 [take m mz conditions_rename|exact(and_left _ _ _ q)|exact(and_right _ _ _ q)|take m rb input_ren|take m ra input_ren|take m rc input_ren|take m fund ArithmeticFusedPathDeclarationSquare.capacity_ren].
Qed.
Definition tables b R N:=HereditaryNormalParameters(sx b)(nx b)Zero Zero R N Zero Zero.
Definition full G P n t h z (m:derives G(conditions P))(r:derives G(read P n t h z)):derives G(input P n t h z).
Proof. exact(and_intro _ _ _ (original_model _ _ m)(and_intro _ _ _ (normal_model _ _ m)r)). Qed.
Theorem fixed G v Z PB PA R n k u a B x ar br ur total nb hb na ha z cc
 (mz:derives G(conditions Z))(mb:derives G(conditions PB))(ma:derives G(conditions PA))(data:derives G(diagram(iterate 256 v)R n k u a B x ar br ur total))
 (rb:derives G(read PB(Succ n)br hb nb))(ra:derives G(read PA n ar ha na))(rc:derives G(pack cc n total z))
 (fund:derives G(radius v Z))(bp:derives G(bounds PB(iterate 1150 v)))(ap:derives G(bounds PA(iterate 1150 v)))(cp:derives G(paid cc(iterate 1100 v))):
 derives G(res Z n na nb z).
Proof.
 eapply ArithmeticNeutralSquarePackages.open_one;[exact rc|];intros J f R0 N h m read0.
 rewrite ArithmeticNeutralClassifierReadback.receipt_ren. pose(P:=tables(rn f cc)R0 N).
 eapply(square J(rename_parameters f Z)(rename_parameters f PB)(rename_parameters f PA)P(iterate 256(rn f v))(rn f R)(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f x)(rn f ar)(rn f br)(rn f ur)(rn f total)(rn f nb)(rn f hb)(rn f na)(rn f ha)(rn f z)h).
 - take m mz conditions_rename.
 - pose proof(m _ data)as d;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren,iterate_rename in d;exact d.
 - take m (full _ _ _ _ _ _ mb rb) input_ren.
 - take m (full _ _ _ _ _ _ ma ra) input_ren.
 - exact read0.
 - eapply room;[take m fund radius_ren| | |].
   + pose proof(m _ bp)as p;rewrite bounds_ren,iterate_rename in p;exact p.
   + pose proof(m _ ap)as p;rewrite bounds_ren,iterate_rename in p;exact p.
   + pose proof(m _ cp)as p;unfold paid in p;cbn [rename_formula]in p;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename,ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename,iterate_rename in p.
     apply and_intro;[eapply transitive;[exact(and_left _ _ _ p)|apply height_monotone;lia]|eapply transitive;[exact(and_right _ _ _ p)|apply height_monotone;lia]].
Qed.
End ArithmeticFusedPathDeclarationSquarePrice.
Print Assumptions ArithmeticFusedPathDeclarationSquarePrice.fixed.
