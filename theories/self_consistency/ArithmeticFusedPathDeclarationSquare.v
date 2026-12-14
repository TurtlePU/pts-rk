(** Commute the literal dependent application substitution with deletion at
    lexical index k. The codomain uses index k+1 and the actual weakening
    of the replacement. The resulting normalized substitution and readback
    are in the designated destination model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticNormalizedFacts ArithmeticTypedSourcePackets
 ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds ArithmeticNeutralInterchangeSquare
 ArithmeticNeutralClassifierReadback ArithmeticElementarySubstitutionReadbackSyntax ArithmeticUniformSubstitutionReadback ArithmeticReadbackCommonChain
 ArithmeticElementaryForwardCapacity ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticTypedModelSyntax.
Module ArithmeticFusedPathDeclarationSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation res Z:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Z)(syntax_table Z)(normal_bound Z)(normal_table Z)).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs). Local Abbreviation out:=ArithmeticSubstitutionInterchangeModelBounds.output.
Local Abbreviation cost:=ArithmeticElementarySubstitutionReadbackSyntax.limit.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition diagram W R n k u a B s ar br ur total:=
 And(orig W R)(And(Le k n)(And(row W R Scope[Succ(Succ n);B])(And(row W R Scope[Succ n;a])(And(row W R Scope[n;u])
 (And(row W R Substitute[Zero;a;B;s])(And(row W R Substitute[k;u;s;total])(And(row W R Shift[Zero;u;ur])
 (And(row W R Substitute[Succ k;ur;B;br])(row W R Substitute[k;u;a;ar]))))))))).
Lemma diagram_ren W R n k u a B s ar br ur total f:rename_formula f(diagram W R n k u a B s ar br ur total)=
 diagram(rn f W)(rn f R)(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f s)(rn f ar)(rn f br)(rn f ur)(rn f total).
Proof. unfold diagram;cbn [rename_formula];rewrite model_rename,!fact_rename;reflexivity. Qed.
Definition plan B A C W:=ArithmeticElementaryForwardCapacity.limit
 (Add (Add (ArithmeticSubstitutionSquareCapacity.ArithmeticSubstitutionSquareCapacity.limit
  (Add (ArithmeticReadbackCommonChain.limit (syntax_bound B)(normal_bound B))(ArithmeticReadbackCommonChain.limit(syntax_bound A)(normal_bound A))))
  (Add(ArithmeticReadbackCommonChain.limit(syntax_bound C)(normal_bound C))W))(normal_bound C)).
Lemma plan_ren B A C W f:rn f(plan B A C W)=plan(rename_parameters f B)(rename_parameters f A)(rename_parameters f C)(rn f W).
Proof. unfold plan;rewrite ArithmeticElementaryForwardCapacity.limit_rename;cbn [rename_term];rewrite ArithmeticSubstitutionSquareCapacity.ArithmeticSubstitutionSquareCapacity.limit_rename;
 cbn [rename_term];rewrite !ArithmeticUniformSubstitutionReadback.readback_limit_rename;reflexivity. Qed.
Definition capacity Z B A C W:=And(Le(plan B A C(out W))(syntax_bound Z))(Le(plan B A C(out W))(normal_bound Z)).
Lemma capacity_ren Z B A C W f:rename_formula f(capacity Z B A C W)=capacity(rename_parameters f Z)(rename_parameters f B)(rename_parameters f A)(rename_parameters f C)(rn f W).
Proof. unfold capacity;cbn [rename_formula];rewrite plan_ren,ArithmeticSubstitutionInterchangeModelBounds.output_rename;reflexivity. Qed.
Definition readings PB PA PC n br nb hb ar na ha total z hz:=And(conditions PB)(And(conditions PA)(And(conditions PC)
 (And(read PB(Succ n)br hb nb)(And(read PA n ar ha na)(read PC n total hz z))))).
Lemma readings_ren PB PA PC n br nb hb ar na ha total z hz f:rename_formula f(readings PB PA PC n br nb hb ar na ha total z hz)=
 readings(rename_parameters f PB)(rename_parameters f PA)(rename_parameters f PC)(rn f n)(rn f br)(rn f nb)(rn f hb)(rn f ar)(rn f na)(rn f ha)(rn f total)(rn f z)(rn f hz).
Proof. unfold readings;cbn [rename_formula];rewrite !conditions_rename,!ArithmeticTypedSourcePackets.read_rename;reflexivity. Qed.
Definition slots PB PA PC W R Z n br nb hb ar na ha total z hz (i:nat):=nth i
 [syntax_bound PB;normal_bound PB;syntax_table PB;normal_table PB;syntax_bound PA;normal_bound PA;syntax_table PA;normal_table PA;
  syntax_bound PC;normal_bound PC;syntax_table PC;normal_table PC;W;R;n;br;nb;hb;ar;na;ha;total;z;hz;
  syntax_bound Z;syntax_table Z;normal_bound Z;normal_table Z]Zero.
Definition commute G Z PB PA PC W R n br nb hb ar na ha total z hz
 (mz:derives G(conditions Z))(mn:derives G(orig W R))(raw:derives G(row W R Substitute[Zero;ar;br;total]))
 (read0:derives G(readings PB PA PC n br nb hb ar na ha total z hz))
 (room:derives G(And(Le(plan PB PA PC W)(syntax_bound Z))(Le(plan PB PA PC W)(normal_bound Z)))):derives G(res Z n na nb z).
Proof.
 pose(p:=slots PB PA PC W R Z n br nb hb ar na ha total z hz). pose(mb:=and_left _ _ _ read0).
 pose(ma:=and_left _ _ _ (and_right _ _ _ read0)). pose(mc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ read0))).
 eapply (ArithmeticNeutralClassifierReadback.square G p).
 unfold ArithmeticElementarySubstitutionReadbackSyntax.inputs,ArithmeticReadbackCommonChain.input,ArithmeticElementarySubstitutionReadbackSyntax.destination.
 repeat first [exact (original_model _ _ mb)|exact (normal_model _ _ mb)|exact (original_model _ _ ma)|exact (normal_model _ _ ma)|
 exact (original_model _ _ mc)|exact (normal_model _ _ mc)|exact (original_model _ _ mz)|exact (normal_model _ _ mz)|exact mn|exact raw|solve[field room]|solve[field read0]|apply and_intro].
Qed.
Theorem square G Z PB PA PC W R n k u a B s ar br ur total nb hb na ha z hz
 (mz:derives G(conditions Z))(src:derives G(diagram W R n k u a B s ar br ur total))
 (read0:derives G(readings PB PA PC n br nb hb ar na ha total z hz))(room:derives G(capacity Z PB PA PC W)):derives G(res Z n na nb z).
Proof.
 pose(inter:=ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B s total br ar
 ltac:(field src)(zero G k)ltac:(field src)ltac:(field src)ltac:(field src)ltac:(field src)ltac:(field src)ltac:(field src)ltac:(field src)ltac:(field src)ltac:(field src)).
 eapply ex_elim;[exact inter|].
 match goal with |-derives (?P::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G P);pose(info:=and_right _ _ _ (here K P))end.
 pose(q:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total)info).
 pose proof(m _ read0)as rr;rewrite readings_ren in rr. pose proof(m _ mz)as mm;rewrite conditions_rename in mm.
 pose proof(m _ room)as ff;rewrite capacity_ren in ff.
 unfold shift_formula;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 eapply (commute _ (rename_parameters S Z) (rename_parameters S PB) (rename_parameters S PA) (rename_parameters S PC) _ _ _ _ _ _ _ _ _ _ _ _);[exact mm|exact(and_left _ _ _ q)|exact(and_right _ _ _ q)|exact rr|exact ff].
Qed.
Theorem fresh G PB PA PC W R n k u a B s ar br ur total nb hb na ha z hz X
 (src:derives G(diagram W R n k u a B s ar br ur total))(read0:derives G(readings PB PA PC n br nb hb ar na ha total z hz))
 (go:forall J f Z,mv G J f->derives J(conditions Z)->derives J(res Z(rn f n)(rn f na)(rn f nb)(rn f z))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(plan PB PA PC(out W)));intros J f R0 N T H m _ _ _ _ mm.
 pose proof(m _ src)as ss;rewrite diagram_ren in ss. pose proof(m _ read0)as rr;rewrite readings_ren in rr.
 eapply(go J f _ m mm),square;[exact mm|exact ss|exact rr|].
 unfold capacity;rewrite <-ArithmeticSubstitutionInterchangeModelBounds.output_rename,<-plan_ren;apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
End ArithmeticFusedPathDeclarationSquare.
Print Assumptions ArithmeticFusedPathDeclarationSquare.square.
Print Assumptions ArithmeticFusedPathDeclarationSquare.fresh.
