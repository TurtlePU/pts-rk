(** Bounded original-table induction, retaining the chosen worker and its
    open frame when passing to a source premise. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticFusedFramedRows ArithmeticFusedStagedSource.
Module ArithmeticFusedFramedRowsFamily.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Definition payload:=(F.family*R.parameters)%type.
Definition map (f:term->term) (p:payload):payload:=(F.map_family f (fst p),R.map f (snd p)).
Lemma map_ext p f h (eq:forall x,f x=h x):map f p=map h p.
Proof. destruct p;unfold map;f_equal;[apply F.map_ext|apply R.map_ext];apply eq. Qed.
Lemma map_comp p f h:map f (map h p)=map (fun x=>f (h x)) p.
Proof. unfold map;cbn [fst snd];rewrite F.map_compose,R.map_comp;reflexivity. Qed.
Lemma map_id p:map (fun x=>x) p=p.
Proof. destruct p;unfold map;cbn;rewrite F.map_id,R.map_id;reflexivity. Qed.
Record family:=Family {original:B.K.parameters; data:payload; reach:term; depth:term}.
Definition action f z:=Family (B.K.map_parameters f (original z)) (map f (data z)) (f (reach z)) (f (depth z)).
Definition schema:I.signature.
Proof.
 refine {|I.schema_family:=family;I.schema_action:=action;I.schema_origin:=original;
 I.schema_spec:=fun z k C t A=>spec (fst (data z)) (snd (data z)) k C (reach z) (depth z) t A|}.
 - intros p f h same;unfold action;f_equal;first [apply B.K.map_parameters_ext|apply map_ext|idtac];apply same.
 - intros p f h;unfold action;cbn [original data reach depth];rewrite B.K.map_parameters_compose,map_comp;reflexivity.
 - intros [o p e g];unfold action;cbn [original data reach depth];rewrite B.K.map_parameters_identity,map_id;reflexivity.
 - reflexivity.
 - intros;apply spec_bounded.
 - intros;apply spec_ren.
 - intros;apply spec_sub.
Defined.
Definition observation:R.S.observation.
Proof. refine {|R.S.payload:=payload;R.S.move:=map;R.S.move_ext:=map_ext;R.S.move_comp:=map_comp;R.S.move_id:=map_id;
 R.S.result_schema:=schema;R.S.at_grade:=fun P p d=>Family (R.F.origin P) p (R.F.reach P) d|};reflexivity. Defined.
End ArithmeticFusedFramedRowsFamily.
Print Assumptions ArithmeticFusedFramedRowsFamily.observation.
